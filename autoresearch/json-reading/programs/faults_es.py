import subprocess as sp, shutil, os, concurrent.futures as cf
SRC=os.path.expanduser("~/.cache/json-reading/thalia/libs/ezschema"); W=os.path.expanduser("~/.cache/json-reading/lab/faults_es"); C="src/check.bend"
F=[("a repeated name gives the last",C,"    case True{}:\n      Some{value}\n    case False{}:\n      others(Unit{})","    case True{}:\n      others(Unit{})\n    case False{}:\n      others(Unit{})"),
("a name kept as part of its text is not found",C,"    case Value.JBind{txt, size, value, others}:\n      member.on(Value.span.eq(txt, size, name), value,","    case Value.JBind{txt, size, value, others}:\n      member.on(False{}, value,"),
("what is no list is not told of",C,"none.if(Json.is_arr(value.of(at)),","none.if(True{},"),
("what is no record is not told of",C,"none.if(Json.is_obj(value.of(at)), _u","none.if(True{}, _u"),
("a list told of as wrong",C,"none.if(Json.is_arr(value.of(at)),","none.if(Bool.not(Json.is_arr(value.of(at))),"),
("a missing field is not told of",C,"      lacking(presence, way, got, value), Nil{}), held(","      Nil{}, Nil{}), held("),
("a wrong value among right ones is left out",C,"    case Wrong{xs} Good{_}:\n      Wrong{xs}\n    case Good{_} Wrong{ys}:\n      Wrong{ys}\n    case Wrong{xs} Wrong{ys}:\n      Wrong{List.append(&2, Value.Json, xs, ys)}\n\n# what was read, with","    case Wrong{_} Good{ys}:\n      Good{ys}\n    case Good{_} Wrong{ys}:\n      Wrong{ys}\n    case Wrong{xs} Wrong{ys}:\n      Wrong{List.append(&2, Value.Json, xs, ys)}\n\n# what was read, with"),
("only the first item's errors are told",C,"      Wrong{List.append(&2, Value.Json, xs, ys)}\n\n# what was read, with","      Wrong{xs}\n\n# what was read, with")]
E0=dict(os.environ,BEND_NO_TELEMETRY="1",BEND_LIB=os.path.expanduser("~/.cache/web-bench/thalia/.ez/lib"))
def one(x):
    i,(name,f,a,b)=x; d=f"{W}/{i}"; shutil.rmtree(d,ignore_errors=True); shutil.copytree(SRC,d)
    s=open(f"{d}/{f}").read()
    if s.count(a)!=1: return f"FAILED to plant ({s.count(a)}): {name}"
    open(f"{d}/{f}","w").write(s.replace(a,b))
    r=sp.run(["bend","PROOF.bend"],cwd=d,capture_output=True,text=True,env=E0); o=r.stdout+r.stderr; loc=[l for l in o.splitlines() if "-->" in l][:1]
    shutil.rmtree(d)
    return ("NOT caught by the proofs: " if "ALL PROOFS CHECK" in o else "ok caught: ")+name+" "+(loc[0].split("/")[-1] if loc else "")
os.makedirs(W,exist_ok=True)
with cf.ThreadPoolExecutor(3) as ex:
    for l in ex.map(one,enumerate(F)): print(l,flush=True)
