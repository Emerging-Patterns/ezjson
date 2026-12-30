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

type S is Data:
  S{ok: Bool, top: Top, more: List<&2, Top>}

def bad() -> S:
  S{False{}, TRoot{}, []}

def put(v: V.Json, top: Top, more: List<&2, Top>) -> S:
  match top:
    case TRoot{}: S{True{}, TDone{v}, more}
    case TArr{items, SValue{}}: S{True{}, TArr{V.JCons{v, items}, SComma{}}, more}
    case TObj{pairs, key, SValue{}}: S{True{}, TObj{V.JPair{key, v, pairs}, "", SComma{}}, more}
    case _: bad()

def put.str(s: String, top: Top, more: List<&2, Top>) -> S:
  match top:
    case TObj{pairs, _, SKey{}}: S{True{}, TObj{pairs, s, SColon{}}, more}
    case other: put(V.JStr{s}, other, more)

def ready(top: Top, new: Top, more: List<&2, Top>) -> S:
  match top:
    case TRoot{}: S{True{}, new, more}
    case TArr{items, SValue{}}: S{True{}, new, TArr{items, SValue{}} <> more}
    case TObj{pairs, key, SValue{}}: S{True{}, new, TObj{pairs, key, SValue{}} <> more}
    case _: bad()

def pop(v: V.Json, more: List<&2, Top>) -> S:
  match more:
    case Nil{}: S{True{}, TDone{v}, Nil{}}
    case Con{t, more}: put(v, t, more)

def comma(top: Top, more: List<&2, Top>) -> S:
  match top:
    case TArr{items, SComma{}}: S{True{}, TArr{items, SValue{}}, more}
    case TObj{pairs, _, SComma{}}: S{True{}, TObj{pairs, "", SKey{}}, more}
    case _: bad()

def colon(top: Top, more: List<&2, Top>) -> S:
  match top:
    case TObj{pairs, k, SColon{}}: S{True{}, TObj{pairs, k, SValue{}}, more}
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

def word.is(n: Bool, t: Bool, f: Bool, top: Top, more: List<&2, Top>) -> S:
  match n t f:
    case True{} _ _: put(V.JNull{}, top, more)
    case False{} True{} _: put(V.JBool{True{}}, top, more)
    case False{} False{} True{}: put(V.JBool{False{}}, top, more)
    case False{} False{} False{}: bad()


def space(+c: U32) -> Bool:
  Bool.or(U32.is_eq(c, 32), Bool.or(U32.is_eq(c, 10), Bool.or(U32.is_eq(c, 13), U32.is_eq(c, 9))))

def ends(+c: U32) -> Bool:
  Bool.or(U32.is_eq(c, 34), Bool.or(U32.is_eq(c, 44), Bool.or(U32.is_eq(c, 58), Bool.or(U32.is_eq(c, 123),
    Bool.or(U32.is_eq(c, 125), Bool.or(U32.is_eq(c, 91), Bool.or(U32.is_eq(c, 93), Bool.or(U32.is_eq(c, 92), space(c)))))))))

def special(+c: U32) -> Bool:
  Bool.or(U32.is_lt(c, 32), Bool.or(U32.is_eq(c, 34), U32.is_eq(c, 92)))


# a text cut in two: what was read, last char first, the char that ended it
# (none at the end of the text), and what follows
type Cut is Data:
  Cut{buf: String, end: U32, rest: String}

def str.scan(s: String, +c: U32, stop: Bool, buf: String) -> Cut:
  match s stop:
    case s True{}: Cut{buf, c, s}
    case SNil{} False{}: Cut{buf, 0, ""}
    case SCon{Chr{+d}, t} False{}: str.scan(t, d, special(d), SCon{Chr{c}, buf})

def str.of(s: String) -> Cut:
  match s:
    case SNil{}: Cut{"", 0, ""}
    case SCon{Chr{+c}, t}: str.scan(t, c, special(c), "")

type Read is Data:
  Read{buf: String, num: V.Num, rest: String}

def word.scan(s: String, +c: U32, stop: Bool, num: V.Num, buf: String) -> Read:
  match s stop:
    case s True{}: Read{buf, num, SCon{Chr{c}, s}}
    case SNil{} False{}: Read{SCon{Chr{c}, buf}, V.num.ok.step(num, c), ""}
    case SCon{Chr{+d}, t} False{}: word.scan(t, d, ends(d), V.num.ok.step(num, c), SCon{Chr{c}, buf})

type N is Data:
  N{ok: Bool, rest: String, top: Top, more: List<&2, Top>}

def on(rest: String, s: S) -> N:
  S{ok, top, more} = s
  N{ok, rest, top, more}

def word.num(ok: Bool, +buf: String, top: Top, more: List<&2, Top>) -> S:
  match ok:
    case True{}: put(V.JNum{String.reverse(buf)}, top, more)
    case False{}: word.is(V.find.eq(buf, "llun"), V.find.eq(buf, "eurt"), V.find.eq(buf, "eslaf"), top, more)

def word.done(w: Read, top: Top, more: List<&2, Top>) -> N:
  Read{buf, num, rest} = w
  on(rest, word.num(V.num.ok.done(num), buf, top, more))

def str.end(q: Bool, buf: String, rest: String, top: Top, more: List<&2, Top>) -> N:
  match q:
    case True{}: on(rest, put.str(String.reverse(buf), top, more))
    case False{}: on(rest, bad())

def str.done(c: Cut, top: Top, more: List<&2, Top>) -> N:
  Cut{buf, end, rest} = c
  str.end(U32.is_eq(end, 34), buf, rest, top, more)

def next.b(+c: U32, op: Bool, cs: Bool, back: Bool, sp: Bool, rest: String, top: Top, more: List<&2, Top>) -> N:
  match op cs back sp:
    case True{} _ _ _: on(rest, ready(top, TArr{V.JNil{}, SValue{}}, more))
    case False{} True{} _ _: on(rest, close.arr(top, more))
    case False{} False{} True{} _: on(rest, bad())
    case False{} False{} False{} True{}: N{True{}, rest, top, more}
    case False{} False{} False{} False{}: word.done(word.scan(rest, c, False{}, V.NStart{}, ""), top, more)

def next(+c: U32, q: Bool, cm: Bool, cl: Bool, op: Bool, cs: Bool, rest: String, top: Top, more: List<&2, Top>) -> N:
  match q cm cl op cs:
    case True{} _ _ _ _: str.done(str.of(rest), top, more)
    case False{} True{} _ _ _: on(rest, comma(top, more))
    case False{} False{} True{} _ _: on(rest, colon(top, more))
    case False{} False{} False{} True{} _: on(rest, ready(top, TObj{V.JNil{}, "", SKey{}}, more))
    case False{} False{} False{} False{} True{}: on(rest, close.obj(top, more))
    case False{} False{} False{} False{} False{}: next.b(c, U32.is_eq(c, 91), U32.is_eq(c, 93), U32.is_eq(c, 92), space(c), rest, top, more)

def done(top: Top) -> Maybe<&2, V.Json>:
  match top:
    case TDone{v}: Some{v}
    case _: None{}

def loop(f: Nat, n: N) -> Maybe<&2, V.Json>:
  match f n:
    case 0n _: None{}
    case 1n+p N{False{}, _, _, _}: None{}
    case 1n+p N{True{}, SNil{}, top, more}: done(top)
    case 1n+p N{True{}, SCon{Chr{+c}, t}, top, more}:
      loop(p, next(c, U32.is_eq(c, 34), U32.is_eq(c, 44), U32.is_eq(c, 58), U32.is_eq(c, 123), U32.is_eq(c, 125), t, top, more))

def parse(txt: String) -> Maybe<&2, V.Json>:
  loop(4294967295n, N{True{}, txt, TRoot{}, []})
