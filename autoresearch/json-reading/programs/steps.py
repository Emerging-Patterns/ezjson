import subprocess as sp, os, shutil
T=os.path.expanduser("~/.cache/json-reading/thalia/libs/ezschema/"); L=os.path.expanduser("~/.cache/json-reading/lab/")
def sub(f,a,b,n=1):
    s=open(T+f).read(); assert s.count(a)==n,(f,a[:60],s.count(a)); open(T+f,"w").write(s.replace(a,b))
def check(name):
    e=dict(os.environ,BEND_NO_TELEMETRY="1",BEND_LIB=os.path.expanduser("~/.cache/web-bench/thalia/.ez/lib"))
    o=sp.run(["bend","PROOF.bend"],cwd=T,capture_output=True,text=True,env=e); t=(o.stdout+o.stderr)
    print(name,"proofs:",[l for l in t.splitlines() if "CHECK" in l or "FAIL" in l][:1],[l.strip()[-70:] for l in t.splitlines() if "-->" in l][:1],flush=True)
    print(sp.run(["bash",L+"es_build.sh","es_new"],capture_output=True,text=True).stdout.strip()[:300]); os.path.exists(L+"es_new") and shutil.move(L+"es_new",L+"es_"+name)
C="src/check.bend"
def s1():
    sub(C,'''def not.list(+at: At) -> List<&2, Value.Json>:
  Bool.pick(List<&2, Value.Json>, Json.is_arr(value.of(at)), Nil{},
    errors.of(Unit, refuse(Unit, "list_type", "a valid list", at)))
''','''# no errors when it is right, else those there are
def none.if(right: Bool, why: Unit -> List<&2, Value.Json>) -> List<&2, Value.Json>:
  match right:
    case True{}:
      Nil{}
    case False{}:
      why(Unit{})

def not.list(+at: At) -> List<&2, Value.Json>:
  none.if(Json.is_arr(value.of(at)),
    _u => errors.of(Unit, refuse(Unit, "list_type", "a valid list", at)))
''')
    sub(C,'''  Bool.pick(List<&2, Value.Json>, Json.is_obj(value.of(at)), Nil{},
    no.record(at))''','''  none.if(Json.is_obj(value.of(at)), _u => no.record(at))''')
    f="src/facts/round_trip.bend"
    sub(f,"""{Bool.pick(List<&2, Value.Json>, isobj, Nil{}, Check.no.record(one))
    == Nil{}""","""{Check.none.if(isobj, _u => Check.no.record(one))
    == Nil{}""")
    sub(f,"{Bool.pick(List<&2, Value.Json>, isobj, Nil{}, Check.no.record(two)) == Nil{}","{Check.none.if(isobj, _u => Check.no.record(two)) == Nil{}")
    sub(f,"""        Bool.pick(List<&2, Value.Json>, Json.is_obj(obj), Nil{},
          Check.no.record(Check.At{way, S.put(name, values, obj)})), Nil{},""","""        Check.none.if(Json.is_obj(obj),
          _u => Check.no.record(Check.At{way, S.put(name, values, obj)})),
        Nil{},""")
    sub(f,"""          xx => Bool.pick(List<&2, Value.Json>, xx, Nil{},
            Check.no.record(Check.At{way, S.put(name, values, obj)})),""","""          xx => Check.none.if(xx,
            _u => Check.no.record(Check.At{way, S.put(name, values, obj)})),""")
    sub("src/facts/sound_values.bend","Bool.pick(List<&2, Value.Json>, xx, Nil{}, Check.no.record(at)),","Check.none.if(xx, _u => Check.no.record(at)),")
def s2():
    sub(C,'''    case S.Row{+name, +says, +presence, +of, +rest} Con{+at, more}:
''','''    case S.Row{+name, +says, +presence, +of, +rest} Con{+at, more}:
      +way = {Json.str(name) <> way.of(at) : List<&2, Value.Json>}
      +value = value.of(at)
      +got = member(value, name)
''')
    sub(C,'''          after(S.Held(presence, S.Of(of)), lacking.in(presence, name, at),
            held(presence, S.Of(of), read(of, given.in(presence, name, at)))),''','''          after(S.Held(presence, S.Of(of)),
            Bool.pick(List<&2, Value.Json>, Json.is_obj(value),
              lacking(presence, way, got, value), Nil{}),
            held(presence, S.Of(of), read(of, given(presence, way, got)))),''')
def s3():
    sub(C,'''  then(Sigma<&2, &2, A, _ => List<&2, A>>, List<&2, A>,
    both(A, List<&2, A>, one, more), pair => cons.on(A, pair))''','''  match one more:
    case Good{x} Good{xs}:
      Good{x <> xs}
    case Wrong{xs} Good{_}:
      Wrong{xs}
    case Good{_} Wrong{ys}:
      Wrong{ys}
    case Wrong{xs} Wrong{ys}:
      Wrong{List.append(&2, Value.Json, xs, ys)}''')
# a member by one walk of the object
def s4():
    sub(C,"""def member(+value: Value.Json, +name: String) -> Maybe<&2, Value.Json>:
  Bool.pick(Maybe<&2, Value.Json>, Json.has(value, name),
    Some{Json.get(value, name)}, None{})
""","""def member(value: Value.Json, name: String) -> Maybe<&2, Value.Json>:
  match value:
    case Value.JObj{members}:
      member.in(members, name)
    case _:
      None{}
""")
    sub(C,"# an object's value of a name, when it has one\n","""# a member's value when it has the name looked for, else what the others have
def member.on(
  same: Bool,
  value: Value.Json,
  others: Unit -> Maybe<&2, Value.Json>
) -> Maybe<&2, Value.Json>:
  match same:
    case True{}:
      Some{value}
    case False{}:
      others(Unit{})

# what some members have for a name
def member.in(members: Value.Json, +name: String) -> Maybe<&2, Value.Json>:
  match members:
    case Value.JPair{key, value, others}:
      member.on(Value.find.eq(key, name), value, _u => member.in(others, name))
    case Value.JBind{txt, size, value, others}:
      member.on(Value.span.eq(txt, size, name), value,
        _u => member.in(others, name))
    case _:
      None{}

# an object's value of a name, when it has one
""")
if __name__=="__main__":
    import sys
    for k in sys.argv[1:]: globals()["s"+k](); check(k)
