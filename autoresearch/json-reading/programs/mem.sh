#!/usr/bin/env bash
# peak memory (VmHWM) of each server under the same load: mem.sh NAME=PATH...
cd "$(dirname "$0")"
for nv in "$@"; do "${nv#*=}" >/dev/null 2>&1 & p=$!; sleep .4
python3 - "${nv%%=*}" $p <<'P'
import sys,socket,re,json
n,p=sys.argv[1:]
hw=lambda: int(re.search(r"VmHWM:\s+(\d+)",open(f"/proc/{p}/status").read())[1])/1024
body=lambda size: json.dumps({"items":[{"id":i,"name":"x"*(size//100-30)} for i in range(100)]}).encode()
def ask(b,times,conns=1):
    ss=[socket.create_connection(("127.0.0.1",3000)) for _ in range(conns)]; c=set()
    for _ in range(times):
        for s in ss: s.sendall(b"POST /deserialization HTTP/1.1\r\nHost: x\r\nContent-Type: application/json\r\nContent-Length: %d\r\n\r\n"%len(b)+b)
        for s in ss:
            g=b""
            while b"\r\n\r\n" not in g:
                d=s.recv(1<<20)
                if not d: break
                g+=d
            c.add(g[9:12].decode())
    [s.close() for s in ss]; return "/".join(c)
o=[f"start {hw():.0f}"]
for name,size,t,k in (("10 KB x500",10**4,500,1),("10 KB x20 on 64 conns",10**4,20,64),("1 MB x10",10**6,10,1),("10 MB x2",10**7,2,1)):
    c=ask(body(size),t,k); o.append(f"{name} ({c}) {hw():.0f}")
print(n,"MB:"," | ".join(o))
P
kill $p; wait $p 2>/dev/null; done
