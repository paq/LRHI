struct V { float4 pos : SV_Position; };
[shader("mesh")]
[numthreads(1,1,1)]
[outputtopology("triangle")]
void meshMain(out vertices V v[3], out indices uint3 tris[1]) {
 SetMeshOutputCounts(3,1);
 v[0]={float4(-1,-1,0,1)}; v[1]={float4(1,-1,0,1)}; v[2]={float4(0,1,0,1)};
 tris[0]=uint3(0,1,2);
}
struct Payload { uint count; };
[shader("amplification")]
[numthreads(1,1,1)]
void taskMain() {
 Payload p = {1};
 DispatchMesh(1,1,1,p);
}
[shader("fragment")]
float4 pixelMain() : SV_Target { return float4(1,0,0,1); }
