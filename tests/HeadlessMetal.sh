#!/bin/sh
# Check actual process images, including transitive framework dependencies.
set -eu
exe=${1:-$(dirname "$0")/.lake/build/bin/smoke}
dir=$(mktemp -d)
trap 'rm -f "$dir/headless" "$dir/gpu" "$dir/fixture" "$dir/invalid" "$dir/disabled"; rmdir "$dir"' EXIT
has_diagnostic() {
    grep -Ei 'failed assertion|Metal (API )?Validation (Error|Warning)|GPU Address Fault|Command buffer execution failed|Metal submission [0-9]+ failed' "$1"
}
status=0
DYLD_PRINT_LIBRARIES=1 "$exe" >"$dir/headless" 2>&1 || status=$?
test "$status" = 2
grep -q 'usage: smoke' "$dir/headless"
grep -q '^dyld' "$dir/headless"
if grep -E '/(Metal|AppKit|QuartzCore)\.framework/' "$dir/headless"; then
    echo "GPU or UI framework loaded on the usage path" >&2
    exit 1
fi
DYLD_PRINT_LIBRARIES=1 MTL_DEBUG_LAYER=1 "$exe" metal --validation >"$dir/gpu" 2>&1 ||
    { tail -20 "$dir/gpu"; exit 1; }
grep -q '/Metal.framework/' "$dir/gpu"
grep -q 'Metal API Validation Enabled' "$dir/gpu"
grep 'ok: Metal validation requires process log inspection' "$dir/gpu"
if has_diagnostic "$dir/gpu"; then exit 1; fi
echo 'ok: validated Metal draw and process log'

# Validation must be enabled before launch. Omitting it is a distinct, unverified state.
if MTL_DEBUG_LAYER=0 "$exe" metal --validation >"$dir/disabled" 2>&1; then
    echo "Metal accepted a request for validation without the layer" >&2
    exit 1
fi
grep -q 'set MTL_DEBUG_LAYER=1' "$dir/disabled"
MTL_DEBUG_LAYER=0 "$exe" metal >"$dir/disabled" 2>&1 || { tail -20 "$dir/disabled"; exit 1; }
grep 'ok: validation not requested' "$dir/disabled"
if grep -q 'ok: no validation errors' "$dir/disabled"; then exit 1; fi

# The invalid child must produce an actual layer diagnostic, even if the layer logs and returns.
cc -std=gnu11 -fobjc-arc -mmacosx-version-min=26.0 -O2 -Wall -Wextra -Wl,-dead_strip \
    -I"$(lean --print-prefix)/include" "$(dirname "$0")/MetalValidation.m" \
    -framework Metal -framework Foundation -o "$dir/fixture"
"$dir/fixture"
status=0
MTL_DEBUG_LAYER=1 "$dir/fixture" invalid >"$dir/invalid" 2>&1 || status=$?
grep -q 'Metal API Validation Enabled' "$dir/invalid"
if ! has_diagnostic "$dir/invalid" >/dev/null || ! grep -iq 'zero length' "$dir/invalid"; then
    cat "$dir/invalid" >&2
    echo "expected a validation diagnostic for a zero-length buffer (exit $status)" >&2
    exit 1
fi
echo "ok: isolated invalid buffer detected in the process log (exit $status)"
