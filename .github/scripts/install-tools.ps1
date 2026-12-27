$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $true

function Install-Archive([string]$Name, [string]$Url, [string]$Sha256) {
    $archive = Join-Path $env:RUNNER_TEMP (Split-Path $Url -Leaf)
    $dest = Join-Path $env:RUNNER_TEMP $Name
    curl --fail --silent --show-error --location --retry 3 --output $archive $Url
    if ((Get-FileHash -LiteralPath $archive -Algorithm SHA256).Hash -ne $Sha256) {
        throw "SHA-256 mismatch for $Url"
    }
    if ($archive.EndsWith('.zip')) {
        Expand-Archive -LiteralPath $archive -DestinationPath $dest
    } else {
        New-Item -ItemType Directory -Path $dest | Out-Null
        tar -xzf $archive -C $dest
    }
}

$elan = 'https://github.com/leanprover/elan/releases/download/v4.5.0'
$slang = 'https://github.com/shader-slang/slang/releases/download/v2026.24.2/slang-2026.24.2'
switch ($env:RUNNER_OS) {
    'Linux' {
        Install-Archive elan-init "$elan/elan-x86_64-unknown-linux-gnu.tar.gz" '797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4'
        Install-Archive slang "$slang-linux-x86_64.tar.gz" '3f44ec49175057f46ec4391d632c0ee32088e44c84b621694f744684cf39bafc'
    }
    'macOS' {
        Install-Archive elan-init "$elan/elan-aarch64-apple-darwin.tar.gz" '168e74a381e01c4d6d322f04dc72ab08fec416cbfb3aaa7805f209231f61acf6'
        Install-Archive slang "$slang-macos-aarch64.tar.gz" 'e32ec16326f23a1fe707d8006c185497f74e85075645ecf87c628d7d7b1f362f'
    }
    'Windows' {
        Install-Archive elan-init "$elan/elan-x86_64-pc-windows-msvc.zip" '299606d5465efeb44be5601366c4867e668ca0bad96cf3d4e25654f8e271853c'
        Install-Archive slang "$slang-windows-x86_64.zip" 'fb138ece3d9d67ecd34006a19cd08e60e089e3bbe2fab6949f6ae7f09bada757'
        Install-Archive dxc 'https://github.com/microsoft/DirectXShaderCompiler/releases/download/v1.10.2611/dxc_2026_11_26.zip' 'c3a3a2ae487b80907671eb2b141749a875fe316f50de228d1bf20eb96374f113'
        foreach ($dll in 'dxcompiler.dll', 'dxil.dll') {
            Copy-Item -LiteralPath "$env:RUNNER_TEMP/dxc/bin/x64/$dll" -Destination "$env:RUNNER_TEMP/slang/bin"
        }
    }
    default { throw "Unsupported runner $env:RUNNER_OS" }
}

# Let elan pick up the project's lean-toolchain on the first Lake invocation.
$env:ELAN_HOME = Join-Path $env:RUNNER_TEMP 'elan'
& "$env:RUNNER_TEMP/elan-init/elan-init" -y --no-modify-path --default-toolchain none
$slangc = Join-Path $env:RUNNER_TEMP $(if ($IsWindows) { 'slang/bin/slangc.exe' } else { 'slang/bin/slangc' })
& $slangc -version
Add-Content -LiteralPath $env:GITHUB_PATH -Value (Join-Path $env:ELAN_HOME 'bin')
Add-Content -LiteralPath $env:GITHUB_ENV -Value "ELAN_HOME=$env:ELAN_HOME", "SLANGC=$slangc"
