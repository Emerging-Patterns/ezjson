import Base
import ../ezjson/src/value.bend as V

# a parser over an owned text: one pass, no tokens, no spans
type Slot is Data:
  SValue{}
  SComma{}
  SKey{}
  SColon{}

type Top is Data:
  TRoot{}
  TDone{v: V.Json}
  TArr{items: V.Json, slot: Slot}
  TObj{pairs: V.Json, key: String, slot: Slot}

type Mode is Data:
  Idle{}
  Word{}
  Str{}
  Esc{}
  Bad{}

type S is Data:
  S{mode: Mode, buf: String, top: Top, more: List<&2, Top>}

def bad() -> S:
  S{Bad{}, "", TRoot{}, []}

def put(v: V.Json, top: Top, more: List<&2, Top>) -> S:
  match top:
    case TRoot{}: S{Idle{}, "", TDone{v}, more}
    case TArr{items, SValue{}}: S{Idle{}, "", TArr{V.JCons{v, items}, SComma{}}, more}
    case TObj{pairs, key, SValue{}}: S{Idle{}, "", TObj{V.JPair{key, v, pairs}, "", SComma{}}, more}
    case _: bad()

def put.str(s: String, top: Top, more: List<&2, Top>) -> S:
  match top:
    case TObj{pairs, _, SKey{}}: S{Idle{}, "", TObj{pairs, s, SColon{}}, more}
    case other: put(V.JStr{s}, other, more)

def ready(top: Top, new: Top, more: List<&2, Top>) -> S:
  match top:
    case TRoot{}: S{Idle{}, "", new, more}
    case TArr{items, SValue{}}: S{Idle{}, "", new, TArr{items, SValue{}} <> more}
    case TObj{pairs, key, SValue{}}: S{Idle{}, "", new, TObj{pairs, key, SValue{}} <> more}
    case _: bad()

def pop(v: V.Json, more: List<&2, Top>) -> S:
  match more:
    case Nil{}: S{Idle{}, "", TDone{v}, Nil{}}
    case Con{t, more}: put(v, t, more)

def comma(top: Top, more: List<&2, Top>) -> S:
  match top:
    case TArr{items, SComma{}}: S{Idle{}, "", TArr{items, SValue{}}, more}
    case TObj{pairs, _, SComma{}}: S{Idle{}, "", TObj{pairs, "", SKey{}}, more}
    case _: bad()

def colon(top: Top, more: List<&2, Top>) -> S:
  match top:
    case TObj{pairs, k, SColon{}}: S{Idle{}, "", TObj{pairs, k, SValue{}}, more}
    case _: bad()

def close.arr(top: Top, more: List<&2, Top>) -> S:
  match top:
    case TArr{V.JNil{}, SValue{}}: pop(V.JArr{V.JNil{}}, more)
    case TArr{items, SComma{}}: pop(V.JArr{V.reverse(items, V.JNil{})}, more)
    case _: bad()

def close.obj(top: Top, more: List<&2, Top>) -> S:
  match top:
    case TObj{V.JNil{}, _, SKey{}}: pop(V.JObj{V.JNil{}}, more)
    case TObj{pairs, _, SComma{}}: pop(V.JObj{V.reverse(pairs, V.JNil{})}, more)
    case _: bad()

def word.num(ok: Bool, raw: String, top: Top, more: List<&2, Top>) -> S:
  match ok:
    case True{}: put(V.JNum{raw}, top, more)
    case False{}: bad()

def word.is(n: Bool, t: Bool, f: Bool, raw: String, top: Top, more: List<&2, Top>) -> S:
  match n t f:
    case True{} _ _: put(V.JNull{}, top, more)
    case False{} True{} _: put(V.JBool{True{}}, top, more)
    case False{} False{} True{}: put(V.JBool{False{}}, top, more)
    case False{} False{} False{}: bad()

def word.first(+raw: String, digit: Bool, top: Top, more: List<&2, Top>) -> S:
  match digit:
    case True{}: word.num(V.num.ok(raw), raw, top, more)
    case False{}: word.is(V.find.eq(raw, "null"), V.find.eq(raw, "true"), V.find.eq(raw, "false"), raw, top, more)

def word.c(raw: String, top: Top, more: List<&2, Top>) -> S:
  match raw:
    case SNil{}: bad()
    case SCon{Chr{+c}, t}: word.first(SCon{Chr{c}, t}, U32.is_lt(c, 58), top, more)

def word(buf: String, st: Top, more: List<&2, Top>) -> S:
  word.c(String.reverse(buf), st, more)

# a char outside of strings and words
def space(+c: U32) -> Bool:
  Bool.or(U32.is_eq(c, 32), Bool.or(U32.is_eq(c, 10), Bool.or(U32.is_eq(c, 13), U32.is_eq(c, 9))))

def idle.b(c: U32, op: Bool, cs: Bool, back: Bool, sp: Bool, top: Top, more: List<&2, Top>) -> S:
  match op cs back sp:
    case True{} _ _ _: ready(top, TArr{V.JNil{}, SValue{}}, more)
    case False{} True{} _ _: close.arr(top, more)
    case False{} False{} True{} _: bad()
    case False{} False{} False{} True{}: S{Idle{}, "", top, more}
    case False{} False{} False{} False{}: S{Word{}, SCon{Chr{c}, ""}, top, more}

def idle.at(+c: U32, q: Bool, cm: Bool, cl: Bool, op: Bool, cs: Bool, top: Top, more: List<&2, Top>) -> S:
  match q cm cl op cs:
    case True{} _ _ _ _: S{Str{}, "", top, more}
    case False{} True{} _ _ _: comma(top, more)
    case False{} False{} True{} _ _: colon(top, more)
    case False{} False{} False{} True{} _: ready(top, TObj{V.JNil{}, "", SKey{}}, more)
    case False{} False{} False{} False{} True{}: close.obj(top, more)
    case False{} False{} False{} False{} False{}: idle.b(c, U32.is_eq(c, 91), U32.is_eq(c, 93), U32.is_eq(c, 92), space(c), top, more)

def idle(+c: U32, top: Top, more: List<&2, Top>) -> S:
  idle.at(c, U32.is_eq(c, 34), U32.is_eq(c, 44), U32.is_eq(c, 58), U32.is_eq(c, 123), U32.is_eq(c, 125), top, more)

def ends(+c: U32) -> Bool:
  Bool.or(U32.is_eq(c, 34), Bool.or(U32.is_eq(c, 44), Bool.or(U32.is_eq(c, 58), Bool.or(U32.is_eq(c, 123),
    Bool.or(U32.is_eq(c, 125), Bool.or(U32.is_eq(c, 91), Bool.or(U32.is_eq(c, 93), Bool.or(U32.is_eq(c, 92), space(c)))))))))

def word.then(c: U32, s: S) -> S:
  S{mode, _, top, more} = s
  match mode:
    case Idle{}: idle(c, top, more)
    case _: bad()

def word.at(c: U32, end: Bool, buf: String, top: Top, more: List<&2, Top>) -> S:
  match end:
    case False{}: S{Word{}, SCon{Chr{c}, buf}, top, more}
    case True{}: word.then(c, word(buf, top, more))

def str.at(c: U32, q: Bool, back: Bool, ctrl: Bool, buf: String, top: Top, more: List<&2, Top>) -> S:
  match q back ctrl:
    case True{} _ _: put.str(String.reverse(buf), top, more)
    case False{} True{} _: S{Esc{}, buf, top, more}
    case False{} False{} True{}: bad()
    case False{} False{} False{}: S{Str{}, SCon{Chr{c}, buf}, top, more}

def step(+c: U32, s: S) -> S:
  S{mode, buf, top, more} = s
  match mode:
    case Str{}: str.at(c, U32.is_eq(c, 34), U32.is_eq(c, 92), U32.is_lt(c, 32), buf, top, more)
    case Word{}: word.at(c, ends(c), buf, top, more)
    case Idle{}: idle(c, top, more)
    case Esc{}: S{Str{}, SCon{Chr{c}, buf}, top, more}
    case Bad{}: bad()

def done(s: S) -> Maybe<&2, V.Json>:
  S{mode, _, top, _} = s
  match mode top:
    case Idle{} TDone{v}: Some{v}
    case _ _: None{}

def end(s: S) -> Maybe<&2, V.Json>:
  S{mode, buf, top, more} = s
  match mode:
    case Word{}: done(word(buf, top, more))
    case m: done(S{m, "", top, more})

def go(txt: String, s: S) -> Maybe<&2, V.Json>:
  match txt:
    case SNil{}: end(s)
    case SCon{Chr{c}, t}: go(t, step(c, s))

def parse(txt: String) -> Maybe<&2, V.Json>:
  go(txt, S{Idle{}, "", TRoot{}, []})
