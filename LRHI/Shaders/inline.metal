#include <metal_stdlib>
#include <metal_raytracing>
using namespace metal;
using namespace raytracing;

struct RayInput { float4 origin; float4 direction; };

kernel void lrhiIntersect(instance_acceleration_structure scene [[buffer(0)]],
                          device const RayInput* rays [[buffer(1)]],
                          device uint4* results [[buffer(2)]],
                          uint id [[thread_position_in_grid]]) {
    RayInput input = rays[id];
    ray r(input.origin.xyz, input.direction.xyz, input.origin.w, input.direction.w);
    intersector<triangle_data, instancing> trace;
    trace.assume_geometry_type(geometry_type::triangle);
    trace.force_opacity(forced_opacity::opaque);
    auto hit = trace.intersect(r, scene, 255);
    results[id] = hit.type == intersection_type::none ? uint4(0) :
        uint4(1, as_type<uint>(hit.distance), hit.primitive_id, hit.instance_id);
}
