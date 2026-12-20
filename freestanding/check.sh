#!/bin/sh
# Builds a printed C file with no libc and no Lean, as C for a freestanding environment or as a
# kernel module would, and checks that the object needs nothing but the functions the file declares.
#
#   check.sh CC MODE SRC OUT -I... : MODE is freestanding or kernel. OUT, the functions the file
#   declares, is written if the check passes.
#
# The object is linked with -nostdlib, and with a weak definition of each function the file
# declares: the link fails on any other symbol, such as a `lean_` function or a `memcpy` the
# compiler added. A linker is the one tool every C toolchain has; `nm` is not always among them.
set -eu
cc=$1 mode=$2 src=$3 out=$4
shift 4
dir=$(dirname "$0")
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# Top-level prototypes: the file's own functions, and the externs it calls.
sed -n 's/^[A-Za-z_][^=(]*[ *]\([A-Za-z_][A-Za-z_0-9]*\)(.*);$/\1/p' "$src" | sort -u > "$tmp/declared"
while read -r f; do
  echo "__attribute__((weak)) void $f(void) {}"
done < "$tmp/declared" > "$tmp/stubs.c"
"$cc" -std=gnu11 -ffreestanding -nostdinc -fno-builtin -w -c "$tmp/stubs.c" -o "$tmp/stubs.o"

# A kernel module is compiled with -D__KERNEL__, as Kbuild does.
case $mode in
  freestanding) flags="-I$dir/include" ;;
  kernel) flags="-D__KERNEL__ -I$dir/kernel" ;;
  *) echo "check.sh: unknown mode $mode" >&2; exit 2 ;;
esac
# shellcheck disable=SC2086
"$cc" -std=gnu11 -O2 -ffreestanding -nostdinc -fwrapv -fno-strict-aliasing \
  -Wall -Wextra -Werror $flags "$@" -c "$src" -o "$tmp/obj.o"
if ! "$cc" -nostdlib -static -Wl,--entry=0 "$tmp/obj.o" "$tmp/stubs.o" -o "$tmp/obj" \
    2> "$tmp/link"; then
  cat "$tmp/link" >&2
  echo "$src ($mode): the object needs a function the file does not declare" >&2
  exit 1
fi
cp "$tmp/declared" "$out"
