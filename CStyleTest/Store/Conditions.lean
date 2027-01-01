module

public import CStyle
public import CStyleTest.Store

/-! One type that provides two structs, with a condition for each, for `CStyleTest.Store.Check`. -/

open CStyle.Ext.Api

#header low {
  typedef struct low low;
  low low_new(void);
  uint32_t low_read(const low *l);
}
#header high {
  typedef struct high high;
  high high_new(void);
  uint32_t high_read(const high *h);
}

bool prop_low(low l) {
  return low_read(&l) <= 2;
}
bool prop_high(high h) {
  return high_read(&h) >= 5;
}

typedef struct {
  uint32_t n;
} level;

level level_low(void) {
  level l = { .n = 1 };
  return l;
}
level level_high(void) {
  level l = { .n = 9 };
  return l;
}
uint32_t level_read(const level *l) {
  return l->n;
}
bool is_low(const level *l) {
  return l->n <= 2;
}
bool is_high(const level *l) {
  return l->n >= 5;
}

#provide low with level { .low_new = level_low, .low_read = level_read } where is_low by decide
#provide high with level { .high_new = level_high, .high_read = level_read } where is_high by decide

#property prop_low of level by
  intro l possible
  simpa [prop_low, level_read, is_low] using possible
#property prop_high of level by
  intro l possible
  simpa [prop_high, level_read, is_high] using possible
