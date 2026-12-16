#!/usr/bin/env bash
# Prints what GCC and Clang give for runtime.c's cases (at -O0 and -O2) and facts.c's facts (on
# this machine and, through Clang, for ARM64 Linux and macOS without running anything).
# Usage: docs/compilers/run.sh [gcc] [clang]
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
gcc=${1:-gcc}
clang=${2:-clang}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT

echo "# $($gcc --version | head -1); $($clang --version | head -1); $(uname -m)"
echo

# Runtime cases: one column per compiler and level.
cols=()
for cc in "$gcc" "$clang"; do
  for opt in -O0 -O2; do
    name="$(basename "$cc")$opt"
    "$cc" "$opt" -w -o "$out/$name" "$here/runtime.c" -lm
    "$out/$name" > "$out/$name.txt"
    cols+=("$name")
  done
done
printf 'case'; printf '\t%s' "${cols[@]}"; echo
cut -f1 "$out/${cols[0]}.txt" | while read -r c; do
  printf '%s' "$c"
  for col in "${cols[@]}"; do printf '\t%s' "$(awk -F'\t' -v c="$c" '$1 == c { print $2 }' "$out/$col.txt")"; done
  echo
done
echo

# Compile-time facts, read from the compiled array.
names=(sizeof_char sizeof_short sizeof_int sizeof_long sizeof_long_long sizeof_pointer
  sizeof_size_t char_is_signed sizeof_enum enum_without_negatives_is_signed
  enum_with_negatives_is_signed sizeof_plain_bits sizeof_cross_bits sizeof_mixed_bits
  sizeof_base packed_before_tag packed_after_body packed_typedef_after_body
  packed_typedef_after_name sizeof_packed_bits char_ab char_xff sizeof_string_xff
  sizeof_u64_bitfield_3_minus_1)
facts_native() {
  printf '#include <stdio.h>\nextern const long long facts[];\nint main(void) { for (int i = 0; i < %d; i++) printf("%%lld\\n", facts[i]); }\n' \
    "${#names[@]}" > "$out/main.c"
  "$1" -w -o "$out/facts" "$here/facts.c" "$out/main.c" && "$out/facts"
}
facts_target() {
  "$clang" --target="$1" -ffreestanding -w -S -emit-llvm -o - "$here/facts.c" \
    | sed -n 's/^@facts = .*\[\(.*\)\].*/\1/p' | tr ',' '\n' | sed 's/ *i64 //'
}
facts_native "$gcc" > "$out/f-gcc"
facts_native "$clang" > "$out/f-clang"
facts_target aarch64-linux-gnu > "$out/f-arm64-linux"
facts_target arm64-apple-macos > "$out/f-arm64-macos"
printf 'fact\tgcc\tclang\tclang-arm64-linux\tclang-arm64-macos\n'
paste <(printf '%s\n' "${names[@]}") "$out/f-gcc" "$out/f-clang" "$out/f-arm64-linux" "$out/f-arm64-macos"
echo

# A character constant outside the basic character set: Clang rejects it.
cat > "$out/e.c" <<'C'
#include <stdio.h>
int main(void) { printf("%d\n", (int)'é'); }
C
for cc in "$gcc" "$clang"; do
  if "$cc" -w -o "$out/e" "$out/e.c" 2>/dev/null; then
    printf 'char_e_acute\t%s\t%s\n' "$(basename "$cc")" "$("$out/e")"
  else
    printf 'char_e_acute\t%s\terror\n' "$(basename "$cc")"
  fi
done
