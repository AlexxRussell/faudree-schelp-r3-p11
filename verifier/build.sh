#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p build/tmp
export TMPDIR="$PWD/build/tmp" CLANG_MODULE_CACHE_PATH="$PWD/build/tmp"
CXX="${CXX:-c++}"
"$CXX" --version > build/compiler.txt
cat build/compiler.txt
"$CXX" -std=c++20 -O3 -Wall -Wextra -Werror replay.cpp -o build/replay
"$CXX" -std=c++20 -O3 -Wall -Wextra -Werror self.cpp -o build/self
if [ "${1:-}" = --checker ]; then exit 0; fi
: "${CADICAL:?Set CADICAL to the built CaDiCaL 3.1.0 source directory}"
"$CXX" -std=c++20 -O3 -Wall -Wextra -Werror -I"$CADICAL/src" generate.cpp "$CADICAL/build/libcadical.a" -o build/generate
