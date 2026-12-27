
// Compiled with the selected ray generation, closest-hit and miss functions.
kernel void lrhiPrepare(device uint* groups [[buffer(0)]], constant uint& count [[buffer(1)]]) {
    groups[0] = (count + 31) / 32;
    groups[1] = 1;
    groups[2] = 1;
}

kernel void lrhiDispatch(instance_acceleration_structure scene [[buffer(0)]],
                         device const RayInput* rays [[buffer(1)]],
                         device uint* pixels [[buffer(2)]],
                         device const uint4* table [[buffer(3)]],
                         constant uint& count [[buffer(4)]],
                         uint id [[thread_position_in_grid]]) {
    if (id >= count) return;
    RayInput input = generateRay(id, rays[id], table[0].yzw);
    ray r(input.origin.xyz, input.direction.xyz, input.origin.w, input.direction.w);
    intersector<triangle_data, instancing> trace;
    trace.assume_geometry_type(geometry_type::triangle);
    trace.force_opacity(forced_opacity::opaque);
    auto hit = trace.intersect(r, scene, 255);
    pixels[id] = hit.type == intersection_type::none ? shadeMiss(id, table[1].yzw) :
        shadeHit(id, hit.distance, hit.primitive_id, hit.instance_id, table[2].yzw);
}
