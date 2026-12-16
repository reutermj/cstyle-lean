//@ n=600
//@ desc=shortest paths on a 128x128 grid with a binary-heap priority queue in arrays
static void heap_push(uint32_t keys[], uint32_t vals[], uint32_t *size, uint32_t key, uint32_t val) {
  uint32_t i = *size;
  *size += 1;
  keys[i] = key;
  vals[i] = val;
  while (i > 0) {
    uint32_t parent = (i - 1) / 2;
    if (keys[parent] <= keys[i]) break;
    uint32_t tk = keys[parent];
    keys[parent] = keys[i];
    keys[i] = tk;
    uint32_t tv = vals[parent];
    vals[parent] = vals[i];
    vals[i] = tv;
    i = parent;
  }
}

static uint32_t heap_pop(uint32_t keys[], uint32_t vals[], uint32_t *size) {
  uint32_t top = vals[0];
  *size -= 1;
  uint32_t n = *size;
  keys[0] = keys[n];
  vals[0] = vals[n];
  uint32_t i = 0;
  while (true) {
    uint32_t l = 2 * i + 1;
    uint32_t r = l + 1;
    uint32_t m = i;
    if (l < n && keys[l] < keys[m]) m = l;
    if (r < n && keys[r] < keys[m]) m = r;
    if (m == i) break;
    uint32_t tk = keys[m];
    keys[m] = keys[i];
    keys[i] = tk;
    uint32_t tv = vals[m];
    vals[m] = vals[i];
    vals[i] = tv;
    i = m;
  }
  return top;
}

static uint64_t run(uint64_t n) {
  uint32_t side = 128;
  uint32_t cells = side * side;
  uint32_t *cost = malloc(sizeof(uint32_t) * cells);
  uint32_t *dist = malloc(sizeof(uint32_t) * cells);
  uint32_t *keys = malloc(sizeof(uint32_t) * cells * 4);
  uint32_t *vals = malloc(sizeof(uint32_t) * cells * 4);
  uint64_t acc = 0;
  for (uint64_t r = 0; r < n; r += 1) {
    uint32_t x = (uint32_t)r + 3u;
    for (uint32_t c = 0; c < cells; c += 1) {
      x = x * 1103515245u + 12345u;
      cost[c] = 1u + (x >> 16) % 9u;
      dist[c] = 0xffffffffu;
    }
    uint32_t size = 0;
    dist[0] = 0;
    heap_push(keys, vals, &size, 0, 0);
    while (size > 0) {
      uint32_t d0 = keys[0];
      uint32_t u = heap_pop(keys, vals, &size);
      if (d0 > dist[u]) continue;
      uint32_t ux = u % side;
      uint32_t uy = u / side;
      for (uint32_t k = 0; k < 4; k += 1) {
        uint32_t v = u;
        bool ok = false;
        if (k == 0 && ux > 0) { v = u - 1; ok = true; }
        if (k == 1 && ux + 1 < side) { v = u + 1; ok = true; }
        if (k == 2 && uy > 0) { v = u - side; ok = true; }
        if (k == 3 && uy + 1 < side) { v = u + side; ok = true; }
        if (ok) {
          uint32_t nd = dist[u] + cost[v];
          if (nd < dist[v]) {
            dist[v] = nd;
            heap_push(keys, vals, &size, nd, v);
          }
        }
      }
    }
    acc += (uint64_t)dist[cells - 1] + (uint64_t)dist[cells / 2];
  }
  return acc;
}
