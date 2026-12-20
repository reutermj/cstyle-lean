#!/bin/sh
# Builds a printed C file as a kernel module would, with no libc and no Lean, and checks that the
# object needs nothing but the functions the file declares.
#
#   check.sh CC SRC OUT -I... : OUT, the functions the file declares, is written if the check passes.
#
# The object is linked with -nostdlib, and with a weak definition of each function the file
# declares: the link fails on any other symbol, such as a `lean_` function or a `memcpy` the
# compiler added. A linker is the one tool every C toolchain has; `nm` is not always among them.
set -eu
cc=$1 src=$2 out=$3
shift 3
dir=$(dirname "$0")
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# Top-level prototypes: the file's own functions, and the externs it calls.
sed -n 's/^[A-Za-z_][^=(]*[ *]\([A-Za-z_][A-Za-z_0-9]*\)(.*);$/\1/p' "$src" | sort -u > "$tmp/declared"
while read -r f; do
  echo "__attribute__((weak)) void $f(void) {}"
done < "$tmp/declared" > "$tmp/stubs.c"
"$cc" -std=gnu11 -ffreestanding -nostdinc -fno-builtin -w -c "$tmp/stubs.c" -o "$tmp/stubs.o"

# Once as freestanding C, once with -D__KERNEL__, as Kbuild compiles it.
for mode in user kernel; do
  case $mode in
    user) flags="-I$dir/include" ;;
    kernel) flags="-D__KERNEL__ -I$dir/kernel" ;;
  esac
  # shellcheck disable=SC2086
  "$cc" -std=gnu11 -O2 -ffreestanding -nostdinc -fwrapv -fno-strict-aliasing \
    -Wall -Wextra -Werror $flags "$@" -c "$src" -o "$tmp/$mode.o"
  if ! "$cc" -nostdlib -static -Wl,--entry=0 "$tmp/$mode.o" "$tmp/stubs.o" -o "$tmp/$mode" \
      2> "$tmp/link"; then
    cat "$tmp/link" >&2
    echo "$src ($mode): the object needs a function the file does not declare" >&2
    exit 1
  fi
done
cp "$tmp/declared" "$out"
