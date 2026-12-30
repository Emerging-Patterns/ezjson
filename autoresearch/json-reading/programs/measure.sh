#!/usr/bin/env bash
# medians of alternating rounds on one core: measure.sh "<name>:<binary>:<stage>" ...
cd "$(dirname "$0")" || exit 1
rounds=${ROUNDS:-5} core=${CORE:-6}
sizes=${SIZES:-"b1k:4000 b10k:400 b100k:40 b1m:4"}
for r in $(seq "$rounds"); do for s in $sizes; do f=${s%:*} n=${s#*:}; for v in "$@"; do
  IFS=: read -r name bin k <<<"$v"
  echo "$f $name $(taskset -c "$core" "./$bin" "$k" "$n" "$f.json")"
done; done; done | python3 -c '
import sys,collections,statistics as st
d=collections.defaultdict(list); out=collections.defaultdict(set); order=[]
for l in sys.stdin:
    f,n,us,*rest=l.split()
    if (f,n) not in d: order.append((f,n))
    d[f,n].append(float(us)); out[f,n].add(" ".join(rest))
for f,n in order:
    v=d[f,n]; print(f"{f}\t{n}\t{st.median(v):.1f}\t{min(v):.1f}-{max(v):.1f}\t{len(out[f,n])==1}")
'
