#!/bin/sh
set -eu
cd "$(dirname "$0")"
./build.sh
exec python3 -B verify_p11.py --generate
