"""Faults in the part of ezhttp's server that the laws do not reach: do the socket checks see them?"""
import subprocess as sp, shutil, os, time, concurrent.futures as cf
H=os.path.expanduser("~/.cache/json-reading/"); W=H+"lab/faults_srv"; os.makedirs(W,exist_ok=True)
F=[("none planted","",""),
("the body starts an octet early","    Bytes.slice(server.octets.join(parts), at, n))","    Bytes.slice(server.octets.join(parts), U32.sub(at, 1), n))"),
("what is left starts at the body","  server.octets.cut(sock, Held.Want{before, ls, at, size}, U32.add(at, n),","  server.octets.cut(sock, Held.Want{before, ls, at, size}, at,"),
("pieces joined last first","      Bytes.concat(List.reverse(&1, Bytes.Bytes, parts))","      Bytes.concat(parts)"),
("a close before the body's end is a whole request","      server.octets.short(sock, parts)\n    case False{}:","      server.octets.whole(sock, Held.Want{\"\", [], 0, 0n}, 0n, parts)\n    case False{}:"),
("nothing after a bodiless head is kept","    case Held.Alone{}:\n      server.head.alone(sock, before, ls, Packed.packed.text(b, U32.add(i, 4),\n        U32.sub(U32.from_nat(Step.step.time.octets(t)), U32.add(i, 4))))","    case Held.Alone{}:\n      server.head.alone(sock, before, ls, Packed.packed.text(b, U32.add(i, 4), 0))")]
E=dict(os.environ,BEND_NO_TELEMETRY="1",CC="/nix/store/75hi697yixxj564sh91h4cx5vmy1iqy2-clang-wrapper-19.1.7/bin/clang",BEND_LIB=os.path.expanduser("~/.cache/web-bench/ezhttp/.ez/lib"))
def one(x):
    i,(name,a,b)=x; d=f"{W}/{i}"; shutil.rmtree(d,ignore_errors=True)
    shutil.copytree(H+"ezhttp",d+"/EZ",ignore=shutil.ignore_patterns(".git",".ez","result"))
    p=d+"/EZ/src/server.bend"; s=open(p).read()
    if a:
        if s.count(a)!=1: return f"FAILED to plant ({s.count(a)}): {name}"
        open(p,"w").write(s.replace(a,b))
    open(d+"/srv.bend","w").write(open(H+"lab/echo_srv.bend").read())
    o=sp.run(["bend","srv.bend","-o","srv"],cwd=d,capture_output=True,text=True,env=E)
    if not os.path.exists(d+"/srv"): return f"FAILED to build: {name} {(o.stdout+o.stderr)[:300]}"
    A,B=3200+2*i,3201+2*i; q=[sp.Popen([H+"lab/echo_srv_old",str(A)],stdout=sp.DEVNULL,stderr=sp.DEVNULL),sp.Popen([d+"/srv",str(B)],stdout=sp.DEVNULL,stderr=sp.DEVNULL)]
    time.sleep(.5); sp.run  # both are up
    t=sp.run(["python3",H+"lab/split.py",str(A),str(B),"250","count"],capture_output=True,text=True).stdout.strip().splitlines()[-1]
    [x.kill() for x in q]; shutil.rmtree(d)
    return f"{name}: {t}"
with cf.ThreadPoolExecutor(3) as ex:
    for l in ex.map(one,enumerate(F)): print(l,flush=True)
