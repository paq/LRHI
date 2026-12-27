#import <QuartzCore/CATransaction.h>
// Offscreen host fixture. The layer and view outlive the LRHI swapchain.
#import <AppKit/AppKit.h>
#import <QuartzCore/CAMetalLayer.h>
#include "../native/lrhi.h"

@interface CoveredWindow : NSWindow
@end
@implementation CoveredWindow
- (NSWindowOcclusionState)occlusionState { return 0; }
@end

static NSWindow* window;
static NSView* host;
static CAMetalLayer* layer;

LRHI_API lean_obj_res test_host_create(void) {
    @autoreleasepool {
        if (getenv("LRHI_VISIBLE_TEST") || getenv("LRHI_COVERED_TEST")) {
            [NSApplication sharedApplication];
            [NSApp finishLaunching];
            Class cls = getenv("LRHI_COVERED_TEST") ? CoveredWindow.class : NSWindow.class;
            window = [[cls alloc] initWithContentRect:NSMakeRect(124, 124, 16, 16)
                                                styleMask:NSWindowStyleMaskBorderless
                                                  backing:NSBackingStoreBuffered defer:NO];
            window.releasedWhenClosed = NO;
            window.level = NSFloatingWindowLevel;
            window.alphaValue = getenv("LRHI_COVERED_TEST") ? 1 : 0;
        }
        host = [[NSView alloc] initWithFrame:NSMakeRect(0, 0, 16, 16)];
        layer = [CAMetalLayer layer];
        host.layer = layer;
        host.wantsLayer = YES;
        if (window) {
            window.contentView = host;
            [window orderFrontRegardless];
        }
        layer.drawableSize = CGSizeMake(16, 16);
        [CATransaction flush];
        return lrhi_ok_u64((uintptr_t)(__bridge void*)layer);
    }
}
LRHI_API lean_obj_res test_host_view(void) {
    return lrhi_ok_u64((uintptr_t)(__bridge void*)host);
}
LRHI_API lean_obj_res test_host_resize(uint32_t size) {
    host.hidden = !size;
    if (size) {
        [window setContentSize:NSMakeSize(size, size)];
        layer.drawableSize = CGSizeMake(size, size);
    }
    [CATransaction flush];
    return lrhi_ok();
}
LRHI_API lean_obj_res test_host_pump(void) {
    @autoreleasepool {
        window.alphaValue = 1;
        [CATransaction flush];
        NSDate* end = [NSDate dateWithTimeIntervalSinceNow:0.05];
        while (window && end.timeIntervalSinceNow > 0) {
            NSEvent* event = [NSApp nextEventMatchingMask:NSEventMaskAny untilDate:end
                                                   inMode:NSDefaultRunLoopMode dequeue:YES];
            if (event) [NSApp sendEvent:event];
        }
        return lrhi_ok();
    }
}
LRHI_API lean_obj_res test_host_destroy(void) {
    const bool restored = host.layer == layer && layer.framebufferOnly && layer.pixelFormat == MTLPixelFormatBGRA8Unorm;
    [window close];
    window = nil;
    host.layer = nil;
    layer = nil;
    host = nil;
    return lean_io_result_mk_ok(lean_box(restored));
}
