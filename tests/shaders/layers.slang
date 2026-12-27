// Needs every mip level of every layer, and does as little as possible with them.
Texture2DArray<float> layers;
RWStructuredBuffer<float> output;

[shader("compute")]
[numthreads(1, 1, 1)]
void readLayers() {
    output[0] = layers.Load(int4(0, 0, 5, 1));
}
