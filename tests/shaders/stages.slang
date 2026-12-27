struct V { float4 pos : SV_Position; };
[shader("vertex")]
V vertexMain(uint id : SV_VertexID) {
    V v;
    v.pos = float4(id == 0 ? -1.0 : (id == 1 ? 1.0 : 0.0), id == 2 ? 1.0 : -1.0, 0.0, 1.0);
    return v;
}
[shader("geometry")]
[maxvertexcount(6)]
void geometryMain(triangle V tri[3], inout TriangleStream<V> output) {
    for (int side = 0; side < 2; ++side) {
        for (int i = 0; i < 3; ++i) {
            V v = tri[i];
            v.pos.x = 0.5 * v.pos.x + (side == 0 ? -0.5 : 0.5);
            output.Append(v);
        }
        output.RestartStrip();
    }
}
struct Factors { float edge[3] : SV_TessFactor; float inside : SV_InsideTessFactor; };
Factors factors(InputPatch<V,3> input) {
    Factors f;
    f.edge[0] = f.edge[1] = f.edge[2] = f.inside = 4;
    return f;
}
[shader("hull")]
[domain("tri")]
[partitioning("integer")]
[outputtopology("triangle_cw")]
[outputcontrolpoints(3)]
[patchconstantfunc("factors")]
V hullMain(InputPatch<V,3> patch, uint i : SV_OutputControlPointID) { return patch[i]; }
[shader("domain")]
[domain("tri")]
V domainMain(Factors f, float3 uvw : SV_DomainLocation, OutputPatch<V,3> patch) {
    V v;
    v.pos = patch[0].pos * uvw.x + patch[1].pos * uvw.y + patch[2].pos * uvw.z;
    v.pos.y += 0.25 * (1.0 - v.pos.x * v.pos.x);
    return v;
}
[shader("fragment")]
float4 pixelMain() : SV_Target { return float4(1,0,0,1); }
