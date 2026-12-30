import Base
import ../ezjson/src/value.bend as V
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes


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
  S{mode: Mode, n: U32, top: Top, more: List<&2, Top>}

def bad() -> S:
  S{Bad{}, 0, TRoot{}, []}

def put(v: V.Json, top: Top, more: List<&2, Top>) -> S:
  match top:
    case TRoot{}: S{Idle{}, 0, TDone{v}, more}
    case TArr{items, SValue{}}: S{Idle{}, 0, TArr{V.JCons{v, items}, SComma{}}, more}
    case TObj{pairs, key, SValue{}}: S{Idle{}, 0, TObj{V.JPair{key, v, pairs}, "", SComma{}}, more}
    case _: bad()

def put.str(s: String, top: Top, more: List<&2, Top>) -> S:
  match top:
    case TObj{pairs, _, SKey{}}: S{Idle{}, 0, TObj{pairs, s, SColon{}}, more}
    case other: put(V.JStr{s}, other, more)

def ready(top: Top, new: Top, more: List<&2, Top>) -> S:
  match top:
    case TRoot{}: S{Idle{}, 0, new, more}
    case TArr{items, SValue{}}: S{Idle{}, 0, new, TArr{items, SValue{}} <> more}
    case TObj{pairs, key, SValue{}}: S{Idle{}, 0, new, TObj{pairs, key, SValue{}} <> more}
    case _: bad()

def pop(v: V.Json, more: List<&2, Top>) -> S:
  match more:
    case Nil{}: S{Idle{}, 0, TDone{v}, Nil{}}
    case Con{t, more}: put(v, t, more)

def comma(top: Top, more: List<&2, Top>) -> S:
  match top:
    case TArr{items, SComma{}}: S{Idle{}, 0, TArr{items, SValue{}}, more}
    case TObj{pairs, _, SComma{}}: S{Idle{}, 0, TObj{pairs, "", SKey{}}, more}
    case _: bad()

def colon(top: Top, more: List<&2, Top>) -> S:
  match top:
    case TObj{pairs, k, SColon{}}: S{Idle{}, 0, TObj{pairs, k, SValue{}}, more}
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

type Buf is Type:
  Buf{a: Array<U32>, s: S}

def peek(a: Array<U32>, +i: U32) -> Array<U32> & U32:
  Bytes.peek(a, i)

# the n octets that end before i, as a text
def cut(f: Nat, r: Array<U32> & U32, +i: U32, acc: String) -> Array<U32> & String:
  match f:
    case 0n:
      (a, _) = r
      (a, acc)
    case 1n+p:
      (a, v) = r
      cut(p, peek(a, (i - 1 : U32)), (i - 1 : U32), SCon{Chr{v}, acc})

def text(a: Array<U32>, +i: U32, +n: U32) -> Array<U32> & String:
  cut(U32.to_nat(n), peek(a, (i - 1 : U32)), (i - 1 : U32), "")

def space(+c: U32) -> Bool:
  Bool.or(U32.is_eq(c, 32), Bool.or(U32.is_eq(c, 10), Bool.or(U32.is_eq(c, 13), U32.is_eq(c, 9))))

def idle.b(c: U32, op: Bool, cs: Bool, back: Bool, sp: Bool, top: Top, more: List<&2, Top>) -> S:
  match op cs back sp:
    case True{} _ _ _: ready(top, TArr{V.JNil{}, SValue{}}, more)
    case False{} True{} _ _: close.arr(top, more)
    case False{} False{} True{} _: bad()
    case False{} False{} False{} True{}: S{Idle{}, 0, top, more}
    case False{} False{} False{} False{}: S{Word{}, 1, top, more}

def idle.at(+c: U32, q: Bool, cm: Bool, cl: Bool, op: Bool, cs: Bool, top: Top, more: List<&2, Top>) -> S:
  match q cm cl op cs:
    case True{} _ _ _ _: S{Str{}, 0, top, more}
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

def text1(a: Array<U32>, +i: U32, +n: U32) -> Array<U32> & String:
  cut(U32.to_nat(U32.min(n, 1)), peek(a, (i - n : U32)), (i - n : U32), "")

def word.got(c: U32, r: Array<U32> & String, top: Top, more: List<&2, Top>) -> Buf:
  (a, raw) = r
  Buf{a, word.then(c, word.c(raw, top, more))}

def word.at(a: Array<U32>, i: U32, c: U32, end: Bool, n: U32, top: Top, more: List<&2, Top>) -> Buf:
  match end:
    case False{}: Buf{a, S{Word{}, U32.add(n, 1), top, more}}
    case True{}: word.got(c, text(a, i, n), top, more)

def str.got(r: Array<U32> & String, top: Top, more: List<&2, Top>) -> Buf:
  (a, raw) = r
  Buf{a, put.str(raw, top, more)}

def str.at(a: Array<U32>, i: U32, q: Bool, back: Bool, ctrl: Bool, n: U32, top: Top, more: List<&2, Top>) -> Buf:
  match q back ctrl:
    case True{} _ _: str.got(text1(a, i, n), top, more)
    case False{} True{} _: Buf{a, S{Esc{}, U32.add(n, 1), top, more}}
    case False{} False{} True{}: Buf{a, bad()}
    case False{} False{} False{}: Buf{a, S{Str{}, U32.add(n, 1), top, more}}

def step(r: Array<U32> & U32, i: U32, s: S) -> Buf:
  (a, +c) = r
  S{mode, n, top, more} = s
  match mode:
    case Str{}: str.at(a, i, U32.is_eq(c, 34), U32.is_eq(c, 92), U32.is_lt(c, 32), n, top, more)
    case Word{}: word.at(a, i, c, ends(c), n, top, more)
    case Idle{}: Buf{a, idle(c, top, more)}
    case Esc{}: Buf{a, S{Str{}, U32.add(n, 1), top, more}}
    case Bad{}: Buf{a, bad()}

def done(s: S) -> Maybe<&2, V.Json>:
  S{mode, _, top, _} = s
  match mode top:
    case Idle{} TDone{v}: Some{v}
    case _ _: None{}

def end.got(r: Array<U32> & String, top: Top, more: List<&2, Top>) -> Maybe<&2, V.Json>:
  (_, raw) = r
  done(word.c(raw, top, more))

def end(a: Array<U32>, i: U32, s: S) -> Maybe<&2, V.Json>:
  S{mode, n, top, more} = s
  match mode:
    case Word{}: end.got(text(a, i, n), top, more)
    case m: done(S{m, 0, top, more})

def go(f: Nat, +i: U32, b: Buf) -> Maybe<&2, V.Json>:
  match f:
    case 0n:
      Buf{a, s} = b
      end(a, i, s)
    case 1n+p:
      Buf{a, s} = b
      go(p, U32.add(i, 1), step(peek(a, i), i, s))

def parse(b: Bytes.Bytes) -> Maybe<&2, V.Json>:
  Bytes.Bytes{len, a} = b
  go(U32.to_nat(len), 0, Buf{a, S{Idle{}, 0, TRoot{}, []}})
