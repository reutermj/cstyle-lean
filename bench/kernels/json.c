//@ n=3000
//@ desc=JSON-like scanner: generate nested arrays of numbers, parse them into a tree of nodes, sum and measure it
typedef struct Node {
  uint32_t kind;
  int64_t value;
  struct Node *child;
  struct Node *next;
} Node;

typedef struct {
  uint32_t pos;
  uint32_t depth;
} Cursor;

static void skip_space(const char text[], Cursor *c) {
  while (text[c->pos] == ' ') {
    c->pos += 1;
  }
}

static Node *parse_value(const char text[], Cursor *c);

static Node *parse_array(const char text[], Cursor *c) {
  Node *arr = malloc(sizeof(Node));
  arr->kind = 1;
  arr->value = 0;
  arr->child = NULL;
  arr->next = NULL;
  c->pos += 1;
  skip_space(text, c);
  Node *items = NULL;
  int64_t count = 0;
  while (text[c->pos] != ']' && text[c->pos] != 0) {
    Node *item = parse_value(text, c);
    item->next = items;
    items = item;
    count += 1;
    skip_space(text, c);
    if (text[c->pos] == ',') {
      c->pos += 1;
      skip_space(text, c);
    }
  }
  c->pos += 1;
  arr->child = items;
  arr->value = count;
  return arr;
}

static Node *parse_value(const char text[], Cursor *c) {
  if (text[c->pos] == '[') {
    return parse_array(text, c);
  }
  Node *num = malloc(sizeof(Node));
  num->kind = 0;
  num->child = NULL;
  num->next = NULL;
  int64_t sign = 1;
  if (text[c->pos] == '-') {
    sign = -1;
    c->pos += 1;
  }
  int64_t v = 0;
  while (text[c->pos] >= '0' && text[c->pos] <= '9') {
    v = v * 10 + (int64_t)(text[c->pos] - '0');
    c->pos += 1;
  }
  num->value = sign * v;
  return num;
}

static int64_t total(const Node *n) {
  if (n == NULL) return 0;
  int64_t here = n->kind == 0 ? n->value : 0;
  return here + total(n->child) + total(n->next);
}

static uint32_t depth(const Node *n) {
  if (n == NULL) return 0;
  uint32_t d = depth(n->child) + (n->kind == 1 ? 1 : 0);
  uint32_t s = depth(n->next);
  return d > s ? d : s;
}

static uint32_t emit_number(char out[], uint32_t pos, uint32_t x) {
  if (x % 3 == 0) {
    out[pos] = '-';
    pos += 1;
  }
  uint32_t v = x % 1000;
  char digits[4];
  uint32_t nd = 0;
  do {
    digits[nd] = (char)('0' + (int32_t)(v % 10));
    nd += 1;
    v /= 10;
  } while (v != 0);
  while (nd > 0) {
    nd -= 1;
    out[pos] = digits[nd];
    pos += 1;
  }
  return pos;
}

static uint64_t run(uint64_t n) {
  uint64_t acc = 0;
  char *text = calloc(20000, sizeof(char));
  for (uint64_t r = 0; r < n; r += 1) {
    uint32_t pos = 0;
    uint32_t x = (uint32_t)r + 7u;
    uint32_t open = 0;
    text[pos] = '[';
    pos += 1;
    open += 1;
    while (pos < 19000) {
      x = x * 1103515245u + 12345u;
      uint32_t choice = (x >> 16) % 8u;
      if (choice == 0 && open < 20) {
        text[pos] = '[';
        pos += 1;
        open += 1;
      } else if (choice == 1 && open > 1) {
        text[pos] = ']';
        text[pos + 1] = ',';
        text[pos + 2] = ' ';
        pos += 3;
        open -= 1;
      } else {
        pos = emit_number(text, pos, x >> 8);
        text[pos] = ',';
        text[pos + 1] = ' ';
        pos += 2;
      }
    }
    while (open > 0) {
      text[pos] = ']';
      pos += 1;
      open -= 1;
    }
    text[pos] = 0;
    Cursor c = {0, 0};
    Node *root = parse_value(text, &c);
    acc += (uint64_t)total(root) + (uint64_t)depth(root) * 1000000 + (uint64_t)c.pos;
  }
  return acc;
}
