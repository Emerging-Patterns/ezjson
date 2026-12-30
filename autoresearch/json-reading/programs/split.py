"""The same requests, split at the same places, to two servers: the replies have to be the same."""
import random, socket, sys, time, concurrent.futures as cf
A, B = int(sys.argv[1]), int(sys.argv[2]); N = int(sys.argv[3]); r = random.Random(11)
H = b"Host: x\r\n"
def body():
    k = r.random(); n = r.choice([0, 1, 2, 5, 60, 700, 5000]) if k < .97 else r.choice([65536, 65400, 140000, 300000])
    return bytes(r.choice(b"ab{}\"\r\n") for _ in range(n)) if r.random() < .6 else bytes(r.randrange(256) for _ in range(n))
def req():
    b = body(); k = r.random(); m = r.choice([b"POST", b"PUT", b"GET"]); t = r.choice([b"/a", b"/\xc3\xa9?q=1", b"/x%20y", b"nope"] + [b"/ok"] * 6)
    v = r.choice([b"1.1"] * 8 + [b"1.0"]); h = r.choice([b"", b"X-A: \xc3\xa9\xff\r\n", b"Accept: */*\r\nConnection: keep-alive\r\n", b"Connection: close\r\n"])
    n = b"%d" % len(b)
    if k < .55: h += r.choice([b"Content-Length: ", b"content-length:"]) + n + b"\r\n"
    elif k < .62: h += b"Content-Length: " + n + b"\r\nContent-Length: " + n + b"\r\n"
    elif k < .66: h += b"Content-Length: " + n + b"\r\nContent-Length: 3\r\n"
    elif k < .70: h += b"Content-Length: " + b"%d" % (len(b) + r.randint(1, 9)) + b"\r\n"      # never whole
    elif k < .73: h += r.choice([b"Content-Length: 4x\r\n", b"Content-Length: 99999999999999\r\n", b"Content-Length: 5000000000\r\n", b"Content-Length : 3\r\n", b" Content-Length: 3\r\n"])
    elif k < .83:
        c = b""; p = 0
        while p < len(b): q = r.randint(1, 4000); c += b"%x\r\n" % len(b[p:p+q]) + b[p:p+q] + b"\r\n"; p += q
        b = c + b"0\r\n\r\n"; h += b"Transfer-Encoding: chunked\r\n"
    elif k < .86: h += b"Transfer-Encoding: chunked\r\nContent-Length: " + n + b"\r\n"
    else: b = b""
    return m + b" " + t + b" HTTP/" + v + b"\r\n" + (H if r.random() < .97 else b"") + h + b"\r\n" + b
def parts():
    raw = b"".join(req() for _ in range(r.choice([1, 1, 1, 2, 3])))
    if r.random() < .05: raw = raw[:r.randint(0, len(raw))]
    cuts = sorted(r.randint(0, len(raw)) for _ in range(r.choice([0, 0, 1, 2, 4])))
    if r.random() < .3: cuts = sorted(cuts + [max(0, raw.find(b"\r\n\r\n") + r.randint(0, 4))])
    return [raw[a:b] for a, b in zip([0] + cuts, cuts + [len(raw)]) if a < b], r.random() < .15
def talk(port, ps, shut):
    s = socket.create_connection(("127.0.0.1", port), 5); s.setsockopt(6, 1, 1); got = b""
    try:
        for p in ps: s.sendall(p); time.sleep(.004)
        if shut: s.shutdown(1)
        s.settimeout(1.3)
        while d := s.recv(1 << 20): got += d
        end = "closed"
    except TimeoutError: end = "open"
    except OSError as e: end = "closed"
    s.close(); return got, end
cases = [parts() for _ in range(N)]
def one(c): return talk(A, *c), talk(B, *c)
kinds = {}; raced = []; bad = 0
with cf.ThreadPoolExecutor(24) as ex:
    for c, (x, y) in zip(cases, ex.map(one, cases)):
        k = x[0][9:12].decode() or "none"; kinds[k] = kinds.get(k, 0) + 1
        if x != y: raced.append((c, x, y))
if len(sys.argv) > 4: print(len(raced), 'of', N, 'differ'); sys.exit()
# a server that closes while the client still sends has its reply cut off by the
# reset: which octets come through is chance, so those are asked 12 times over
side = [0, 0]
for c, x, y in raced:
    full = max((x[0], y[0]), key=len)
    side[0] += x[0] != full; side[1] += y[0] != full
    a = {talk(A, *c) for _ in range(12)}; b = {talk(B, *c) for _ in range(12)}
    if max(a) != max(b) or any(not max(a)[0].startswith(g[0]) for g in a | b): bad += 1; print("FAILED", c[0][0][:70], [g[0][:60] for g in a], [g[0][:60] for g in b])
print("ok" if not bad else "FAILED", N, "connections, first replies", kinds, "| cut off by a reset: first server", side[0], "second", side[1], "| really different", bad)
