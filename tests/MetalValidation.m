// Isolate the intentionally invalid API call from the good draw and the test runner.
#include "../native/metal.m"
#include <assert.h>
#include <signal.h>
#include <unistd.h>

static void expected_abort(int code) { _exit(128 + code); }

int main(int argc, const char* argv[]) {
    @autoreleasepool {
        if (argc == 2 && !strcmp(argv[1], "invalid")) {
            // The debug layer may log or abort. In either case require a real diagnostic.
            id<MTLDevice> gpu = MTLCreateSystemDefaultDevice();
            if (!gpu) return 2;
            signal(SIGABRT, expected_abort);
            (void)[gpu newBufferWithLength:0 options:MTLResourceStorageModeShared];
            return 0;
        }

        // Interleaved scene submissions must not evict the previous present,
        // even when every drawable's point has the same remainder modulo 64.
        lrhi_present_history history = {0};
        for (unsigned i = 0; i < LRHI_HISTORY; ++i) {
            const uint64_t point = 1 + i * LRHI_HISTORY;
            const unsigned slot = lrhi_reserve_present(&history, point);
            assert(lrhi_present_time(&history, point) == LRHI_UNKNOWN);
            lrhi_finish_present(&history, slot, point, i ? 1000 + i : LRHI_DROPPED);
        }
        assert(lrhi_present_time(&history, 1) == LRHI_DROPPED);
        assert(lrhi_present_time(&history, 2) == LRHI_UNKNOWN);
        for (unsigned i = 1; i < LRHI_HISTORY; ++i)
            assert(lrhi_present_time(&history, 1 + i * LRHI_HISTORY) == 1000 + i);
        const unsigned reused = lrhi_reserve_present(&history, 9001);
        lrhi_finish_present(&history, reused, 1, 10101);
        assert(lrhi_present_time(&history, 9001) == LRHI_UNKNOWN);
        assert(lrhi_present_time(&history, 1) == LRHI_UNKNOWN);
        assert(lrhi_present_time(&history, 1 + LRHI_HISTORY) == 1001);
        puts("ok: 64 presents with interleaved submissions and late feedback");

        LRHIDevice* d = [LRHIDevice new];
        d->feedbackReady = dispatch_group_create();
        uint64_t failures = 99;
        assert(mtl_validation_snapshot(d, &failures) == LRHI_VALIDATION_OFF && !failures);
        d->validation = YES;
        assert(mtl_validation_snapshot(d, &failures) == LRHI_VALIDATION_UNSUPPORTED && !failures);
        // Inject late completion feedback without submitting work that could fault the GPU.
        NSError* error = [NSError errorWithDomain:@"fixture" code:17 userInfo:nil];
        dispatch_group_async(d->feedbackReady, dispatch_get_global_queue(QOS_CLASS_DEFAULT, 0), ^{
            mtl_record_failure(d, 42, error);
            mtl_record_failure(d, 43, [NSError errorWithDomain:@"fixture" code:18 userInfo:nil]);
        });
        assert(mtl_validation_snapshot(d, &failures) == LRHI_VALIDATION_UNSUPPORTED && failures == 2);
        assert(d.loss == error && d->failures.count == 2);
        assert([d->failures[0] containsString:@"submission 42 failed (17)"]);
        assert([d->failures[1] containsString:@"submission 43 failed (18)"]);
        for (unsigned i = 44; i <= 106; ++i) mtl_record_failure(d, i, error);
        assert(mtl_validation_snapshot(d, &failures) == LRHI_VALIDATION_UNSUPPORTED && failures == 65);
        assert(d->failures.count == 64 && [d->failures[0] containsString:@"submission 43"]);
        puts("ok: late Metal failure feedback and unavailable layer counts");
    }
    return 0;
}
