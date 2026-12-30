#!/usr/bin/env bash
# instructions a small request takes on each server: small.sh SERVER...
cd "$(dirname "$0")"; V=$(ls -d /nix/store/*valgrind-3*/bin/valgrind | head -1); T=$(mktemp -d)
for v in "$@"; do for n in 1 201; do $V --tool=callgrind --callgrind-out-file=$T/$n ./$v >/dev/null 2>/dev/null & p=$!; sleep 2.2; python3 askp.py $n >/dev/null; kill -TERM $p; wait $p 2>/dev/null; done
a=$(command grep -m1 "^summary\|^totals" $T/1 | awk '{print $2}'); b=$(command grep -m1 "^summary\|^totals" $T/201 | awk '{print $2}'); echo "$v $(( (b-a)/200 ))"; done
