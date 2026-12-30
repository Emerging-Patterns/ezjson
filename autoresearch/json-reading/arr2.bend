import Base
import ../ezjson/src/value.bend as V
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes


# a parser over an owned text: one pass, no tokens, no spans
type Text is Data:
  T0{}
  T1{more: Text, a: U32}
  T3{more: Text, a: U32, b: U32, c: U32}
  T7{more: Text, a: U32, b: U32, c: U32, d: U32, e: U32, f: U32, g: U32}

type J is Data:
  JNull{}
  JBool{b: Bool}
  JNum{raw: Text}
  JStr{s: Text}
  JArr{items: J}
  JObj{pairs: J}
  JNil{}
  JCons{rest: J, v: J}
  JPair{rest: J, k: Text, v: J}

def reverse(j: J, acc: J) -> J:
  match j:
    case JCons{rest, v}: reverse(rest, JCons{acc, v})
    case JPair{rest, k, v}: reverse(rest, JPair{acc, k, v})
    case _: acc

type Slot is Data:
  SValue{}
  SComma{}
  SKey{}
  SColon{}

type Top is Data:
  TRoot{}
  TDone{v: J}
  TArr{items: J, slot: Slot}
  TObj{pairs: J, key: Text, slot: Slot}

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

def put(v: J, top: Top, more: List<&2, Top>) -> S:
  match top:
    case TRoot{}: S{Idle{}, 0, TDone{v}, more}
    case TArr{items, SValue{}}: S{Idle{}, 0, TArr{JCons{items, v}, SComma{}}, more}
    case TObj{pairs, key, SValue{}}: S{Idle{}, 0, TObj{JPair{pairs, key, v}, T0{}, SComma{}}, more}
    case _: bad()

def put.str(s: Text, top: Top, more: List<&2, Top>) -> S:
  match top:
    case TObj{pairs, _, SKey{}}: S{Idle{}, 0, TObj{pairs, s, SColon{}}, more}
    case other: put(JStr{s}, other, more)

def ready(top: Top, new: Top, more: List<&2, Top>) -> S:
  match top:
    case TRoot{}: S{Idle{}, 0, new, more}
    case TArr{items, SValue{}}: S{Idle{}, 0, new, TArr{items, SValue{}} <> more}
    case TObj{pairs, key, SValue{}}: S{Idle{}, 0, new, TObj{pairs, key, SValue{}} <> more}
    case _: bad()

def pop(v: J, more: List<&2, Top>) -> S:
  match more:
    case Nil{}: S{Idle{}, 0, TDone{v}, Nil{}}
    case Con{t, more}: put(v, t, more)

def comma(top: Top, more: List<&2, Top>) -> S:
  match top:
    case TArr{items, SComma{}}: S{Idle{}, 0, TArr{items, SValue{}}, more}
    case TObj{pairs, _, SComma{}}: S{Idle{}, 0, TObj{pairs, T0{}, SKey{}}, more}
    case _: bad()

def colon(top: Top, more: List<&2, Top>) -> S:
  match top:
    case TObj{pairs, k, SColon{}}: S{Idle{}, 0, TObj{pairs, k, SValue{}}, more}
    case _: bad()

def close.arr(top: Top, more: List<&2, Top>) -> S:
  match top:
    case TArr{JNil{}, SValue{}}: pop(JArr{JNil{}}, more)
    case TArr{items, SComma{}}: pop(JArr{reverse(items, JNil{})}, more)
    case _: bad()

def close.obj(top: Top, more: List<&2, Top>) -> S:
  match top:
    case TObj{JNil{}, _, SKey{}}: pop(JObj{JNil{}}, more)
    case TObj{pairs, _, SComma{}}: pop(JObj{reverse(pairs, JNil{})}, more)
    case _: bad()

def same(t: Text, s: String) -> Bool:
  match t s:
    case T0{} SNil{}: True{}
    case T1{m, a} SCon{Chr{x}, s}: Bool.and(U32.is_eq(a, x), same(m, s))
    case T3{m, a, b, c} SCon{Chr{x}, SCon{Chr{y}, SCon{Chr{z}, s}}}: Bool.and(Bool.and(U32.is_eq(a, x), Bool.and(U32.is_eq(b, y), U32.is_eq(c, z))), same(m, s))
    case _ _: False{}

def num(t: Text, st: V.Num) -> Bool:
  match t:
    case T0{}: V.num.ok.done(st)
    case T1{m, a}: num(m, V.num.ok.step(st, a))
    case T3{m, a, b, c}: num(m, V.num.ok.step(V.num.ok.step(V.num.ok.step(st, a), b), c))
    case T7{m, a, b, c, d, e, f, g}: num(m, V.num.ok.step(V.num.ok.step(V.num.ok.step(V.num.ok.step(V.num.ok.step(V.num.ok.step(V.num.ok.step(st, a), b), c), d), e), f), g))

def word.num(ok: Bool, raw: Text, top: Top, more: List<&2, Top>) -> S:
  match ok:
    case True{}: put(JNum{raw}, top, more)
    case False{}: bad()

def word.same(n: Bool, t: Bool, f: Bool, top: Top, more: List<&2, Top>) -> S:
  match n t f:
    case True{} _ _: put(JNull{}, top, more)
    case False{} True{} _: put(JBool{True{}}, top, more)
    case False{} False{} True{}: put(JBool{False{}}, top, more)
    case False{} False{} False{}: bad()

def digit(+c: U32) -> Bool:
  U32.is_lt(c, 58)

def digits(t: Text) -> Bool:
  match t:
    case T0{}: False{}
    case T1{_, a}: digit(a)
    case T3{_, a, _, _}: digit(a)
    case T7{_, a, _, _, _, _, _, _}: digit(a)

def word.first(+raw: Text, digit: Bool, top: Top, more: List<&2, Top>) -> S:
  match digit:
    case True{}: word.num(num(raw, V.NStart{}), raw, top, more)
    case False{}: word.same(same(raw, "null"), same(raw, "true"), same(raw, "false"), top, more)

def word.c(+raw: Text, top: Top, more: List<&2, Top>) -> S:
  word.first(raw, digits(raw), top, more)

type Buf is Type:
  Buf{a: Array<U32>, s: S}

def peek(a: Array<U32>, +i: U32) -> Array<U32> & U32:
  Bytes.peek(a, i)

# the n octets that end before i, as a text
def seven.g(r: Array<U32> & U32, a: U32, b: U32, c: U32, d: U32, e: U32, f: U32, t: Text) -> Array<U32> & Text:
  (ar, g) = r
  (ar, T7{t, a, b, c, d, e, f, g})
def seven.f(r: Array<U32> & U32, +i: U32, a: U32, b: U32, c: U32, d: U32, e: U32, t: Text) -> Array<U32> & Text:
  (ar, f) = r
  seven.g(peek(ar, U32.add(i, 6)), a, b, c, d, e, f, t)
def seven.e(r: Array<U32> & U32, +i: U32, a: U32, b: U32, c: U32, d: U32, t: Text) -> Array<U32> & Text:
  (ar, e) = r
  seven.f(peek(ar, U32.add(i, 5)), i, a, b, c, d, e, t)
def seven.d(r: Array<U32> & U32, +i: U32, a: U32, b: U32, c: U32, t: Text) -> Array<U32> & Text:
  (ar, d) = r
  seven.e(peek(ar, U32.add(i, 4)), i, a, b, c, d, t)
def seven.c(r: Array<U32> & U32, +i: U32, a: U32, b: U32, t: Text) -> Array<U32> & Text:
  (ar, c) = r
  seven.d(peek(ar, U32.add(i, 3)), i, a, b, c, t)
def seven.b(r: Array<U32> & U32, +i: U32, a: U32, t: Text) -> Array<U32> & Text:
  (ar, b) = r
  seven.c(peek(ar, U32.add(i, 2)), i, a, b, t)
def seven.a(r: Array<U32> & U32, +i: U32, t: Text) -> Array<U32> & Text:
  (ar, a) = r
  seven.b(peek(ar, U32.add(i, 1)), i, a, t)

def three.c(r: Array<U32> & U32, a: U32, b: U32, t: Text) -> Array<U32> & Text:
  (ar, c) = r
  (ar, T3{t, a, b, c})
def three.b(r: Array<U32> & U32, +i: U32, a: U32, t: Text) -> Array<U32> & Text:
  (ar, b) = r
  three.c(peek(ar, U32.add(i, 2)), a, b, t)
def three.a(r: Array<U32> & U32, +i: U32, t: Text) -> Array<U32> & Text:
  (ar, a) = r
  three.b(peek(ar, U32.add(i, 1)), i, a, t)
def one.a(r: Array<U32> & U32, t: Text) -> Array<U32> & Text:
  (ar, a) = r
  (ar, T1{t, a})

# n octets that end before i, in front of t
def cut(n: Nat, +i: U32, r: Array<U32> & Text) -> Array<U32> & Text:
  match n:
    case 0n: r
    case 1n+(1n+(1n+(1n+(1n+(1n+(1n+p)))))):
      (a, t) = r
      cut(p, (i - 7 : U32), seven.a(peek(a, (i - 7 : U32)), (i - 7 : U32), t))
    case 1n+(1n+(1n+p)):
      (a, t) = r
      cut(p, (i - 3 : U32), three.a(peek(a, (i - 3 : U32)), (i - 3 : U32), t))
    case 1n+p:
      (a, t) = r
      cut(p, (i - 1 : U32), one.a(peek(a, (i - 1 : U32)), t))

def text(a: Array<U32>, +i: U32, +n: U32) -> Array<U32> & Text:
  cut(U32.to_nat(n), i, (a, T0{}))

def space(+c: U32) -> Bool:
  Bool.or(U32.is_eq(c, 32), Bool.or(U32.is_eq(c, 10), Bool.or(U32.is_eq(c, 13), U32.is_eq(c, 9))))

def idle.b(c: U32, op: Bool, cs: Bool, back: Bool, sp: Bool, top: Top, more: List<&2, Top>) -> S:
  match op cs back sp:
    case True{} _ _ _: ready(top, TArr{JNil{}, SValue{}}, more)
    case False{} True{} _ _: close.arr(top, more)
    case False{} False{} True{} _: bad()
    case False{} False{} False{} True{}: S{Idle{}, 0, top, more}
    case False{} False{} False{} False{}: S{Word{}, 1, top, more}

def idle.at(+c: U32, q: Bool, cm: Bool, cl: Bool, op: Bool, cs: Bool, top: Top, more: List<&2, Top>) -> S:
  match q cm cl op cs:
    case True{} _ _ _ _: S{Str{}, 0, top, more}
    case False{} True{} _ _ _: comma(top, more)
    case False{} False{} True{} _ _: colon(top, more)
    case False{} False{} False{} True{} _: ready(top, TObj{JNil{}, T0{}, SKey{}}, more)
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

def word.got(c: U32, r: Array<U32> & Text, top: Top, more: List<&2, Top>) -> Buf:
  (a, raw) = r
  Buf{a, word.then(c, word.c(raw, top, more))}

def word.at(a: Array<U32>, i: U32, c: U32, end: Bool, n: U32, top: Top, more: List<&2, Top>) -> Buf:
  match end:
    case False{}: Buf{a, S{Word{}, U32.add(n, 1), top, more}}
    case True{}: word.got(c, text(a, i, n), top, more)

def str.got(r: Array<U32> & Text, top: Top, more: List<&2, Top>) -> Buf:
  (a, raw) = r
  Buf{a, put.str(raw, top, more)}

def str.at(a: Array<U32>, i: U32, q: Bool, back: Bool, ctrl: Bool, n: U32, top: Top, more: List<&2, Top>) -> Buf:
  match q back ctrl:
    case True{} _ _: str.got(text(a, i, n), top, more)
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

def done(s: S) -> Maybe<&2, J>:
  S{mode, _, top, _} = s
  match mode top:
    case Idle{} TDone{v}: Some{v}
    case _ _: None{}

def end.got(r: Array<U32> & Text, top: Top, more: List<&2, Top>) -> Maybe<&2, J>:
  (_, raw) = r
  done(word.c(raw, top, more))

def end(a: Array<U32>, i: U32, s: S) -> Maybe<&2, J>:
  S{mode, n, top, more} = s
  match mode:
    case Word{}: end.got(text(a, i, n), top, more)
    case m: done(S{m, 0, top, more})

def go(f: Nat, +i: U32, b: Buf) -> Maybe<&2, J>:
  match f:
    case 0n:
      Buf{a, s} = b
      end(a, i, s)
    case 1n+p:
      Buf{a, s} = b
      go(p, U32.add(i, 1), step(peek(a, i), i, s))

def parse(b: Bytes.Bytes) -> Maybe<&2, J>:
  Bytes.Bytes{len, a} = b
  go(U32.to_nat(len), 0, Buf{a, S{Idle{}, 0, TRoot{}, []}})
