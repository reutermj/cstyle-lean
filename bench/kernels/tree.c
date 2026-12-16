//@ n=5000
//@ desc=binary search tree: recursive insert of 1000 keys, then 1000 lookups
typedef struct Tree {
  uint64_t key;
  uint64_t count;
  struct Tree *left;
  struct Tree *right;
} Tree;

static Tree *tree_insert(Tree *t, uint64_t k) {
  if (t == NULL) {
    Tree *n = malloc(sizeof(Tree));
    n->key = k;
    n->count = 1;
    n->left = NULL;
    n->right = NULL;
    return n;
  }
  if (k < t->key) {
    t->left = tree_insert(t->left, k);
  } else if (k > t->key) {
    t->right = tree_insert(t->right, k);
  } else {
    t->count += 1;
  }
  return t;
}

static uint64_t find(const Tree *t, uint64_t k) {
  const Tree *p = t;
  while (p != NULL) {
    if (k < p->key) {
      p = p->left;
    } else if (k > p->key) {
      p = p->right;
    } else {
      return p->count;
    }
  }
  return 0;
}

static uint64_t run(uint64_t n) {
  uint64_t acc = 0;
  for (uint64_t r = 0; r < n; r += 1) {
    Tree *t = NULL;
    uint64_t x = r + 1;
    for (uint32_t i = 0; i < 1000; i += 1) {
      x = x * 6364136223846793005 + 1442695040888963407;
      t = tree_insert(t, x >> 52);
    }
    for (uint32_t j = 0; j < 1000; j += 1) {
      x = x * 6364136223846793005 + 1442695040888963407;
      acc += find(t, x >> 52);
    }
  }
  return acc;
}
