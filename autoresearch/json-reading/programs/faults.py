"""Plants one fault at a time in a copy of ezhttp and says whether PROOF.bend still checks."""
import subprocess as sp, shutil, os, sys, concurrent.futures as cf
SRC=os.path.expanduser("~/.cache/json-reading/ezhttp"); W=os.path.expanduser("~/.cache/json-reading/lab/faults")
F=[("a body one octet longer than its length","src/held.bend","      Measured{n}\n","      Measured{1n+n}\n"),
("two lengths leave the next request","src/held.bend","    case Nil{} Con{_, Nil{}}:\n      Some{left}\n    case _ _:\n      None{}","    case Nil{} Con{_, _}:\n      Some{left}\n    case _ _:\n      None{}"),
("a bad request's connection goes on","src/held.bend","match bad:\n    case True{}:\n      Next.Ends{}","match bad:\n    case True{}:\n      Next.Goes{False{}, left}"),
("a chunked body is not waited for","src/held.bend","    case Http.Chunked{}:\n      Followed{}","    case Http.Chunked{}:\n      Alone{}"),
("a target of any form is taken","src/held.bend","    case False{}:\n      Http.Bad{\"the request-target is not in origin-form\"}","    case False{}:\n      Http.Request{method, target, [], \"\"}"),
("octet 128 is ASCII","src/held.bend","U32.is_lt(octet, 128)","U32.is_lt(octet, 129)"),
("text is never decoded","src/held.bend","    case False{}:\n      Qs.octets.text(s)","    case False{}:\n      s"),
("only the last octet is looked at","src/held.bend","Bool.and(U32.is_lt(octet, 128), ascii))","U32.is_lt(octet, 128))"),
("the length is counted from the start","src/held.bend","Nat.add(U32.to_nat(at), size)","size")]
def one(x):
    i,(name,f,a,b)=x; d=f"{W}/{i}"; shutil.rmtree(d,ignore_errors=True)
    shutil.copytree(SRC,d,ignore=shutil.ignore_patterns(".git",".ez","result")); s=open(f"{d}/{f}").read()
    if s.count(a)!=1: return f"FAILED to plant ({s.count(a)}): {name}"
    open(f"{d}/{f}","w").write(s.replace(a,b))
    r=sp.run(["bend","PROOF.bend"],cwd=d,capture_output=True,text=True); o=r.stdout+r.stderr
    loc=[l for l in o.splitlines() if "-->" in l][:1]
    shutil.rmtree(d)
    return ("FAILED not caught: " if "ALL PROOFS CHECK" in o else "ok caught: ")+name+" "+(loc[0].split("/")[-1] if loc else "")
os.makedirs(W,exist_ok=True)
with cf.ThreadPoolExecutor(3) as ex:
    for l in ex.map(one,enumerate(F)): print(l,flush=True)
