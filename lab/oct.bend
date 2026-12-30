import Base
import ../ezjson/src/value.bend as V
import ../ezjson/src/lex.bend as Lex
import ../ezjson/src/parse.bend as Parse
import ../ezjson/src/read.bend as R

# --- octets as UTF-8
type Utf is Data:
  Whole{}
  Part{cp: U32, left: Nat, lo: U32, hi: U32}

type Out is Data:
  Out0{st: Utf}
  Out1{c: Char, st: Utf}
  Out2{c: Char, d: Char, st: Utf}

def lead4(+b: U32, a: Bool, z: Bool, s: Bool) -> Utf:
  match a z s:
    case True{} _ _: Part{U32.and(b, 7), 2n, 144, 191}
    case False{} True{} _: Part{U32.and(b, 7), 2n, 128, 143}
    case False{} False{} True{}: Part{U32.and(b, 7), 2n, 128, 191}
    case False{} False{} False{}: Whole{}

def lead3(+b: U32, a: Bool, z: Bool, s: Bool) -> Utf:
  match a z s:
    case True{} _ _: Part{U32.and(b, 15), 1n, 160, 191}
    case False{} True{} _: Part{U32.and(b, 15), 1n, 128, 159}
    case False{} False{} True{}: Part{U32.and(b, 15), 1n, 128, 191}
    case False{} False{} False{}: lead4(b, U32.is_eq(b, 240), U32.is_eq(b, 244), Bool.and(U32.is_lt(240, b), U32.is_lt(b, 244)))

def lead2(+b: U32, two: Bool) -> Utf:
  match two:
    case True{}: Part{U32.and(b, 31), 0n, 128, 191}
    case False{}: lead3(b, U32.is_eq(b, 224), U32.is_eq(b, 237), Bool.and(U32.is_lt(224, b), U32.is_lt(b, 240)))

def lead.out(st: Utf) -> Out:
  match st:
    case Whole{}: Out1{Chr{65533}, Whole{}}
    case st: Out0{st}

def lead(+b: U32, ascii: Bool) -> Out:
  match ascii:
    case True{}: Out1{Chr{b}, Whole{}}
    case False{}: lead.out(lead2(b, Bool.and(U32.is_le(194, b), U32.is_lt(b, 224))))

def again(o: Out) -> Out:
  match o:
    case Out0{st}: Out1{Chr{65533}, st}
    case Out1{c, st}: Out2{Chr{65533}, c, st}
    case o: o

def more(+cp: U32, left: Nat, fits: Bool, +b: U32) -> Out:
  match left fits:
    case 0n True{}: Out1{Chr{U32.or(U32.shln(cp, 6n), U32.and(b, 63))}, Whole{}}
    case 1n+l True{}: Out0{Part{U32.or(U32.shln(cp, 6n), U32.and(b, 63)), l, 128, 191}}
    case _ False{}: again(lead(b, U32.is_lt(b, 128)))

def step(st: Utf, +b: U32) -> Out:
  match st:
    case Whole{}: lead(b, U32.is_lt(b, 128))
    case Part{cp, left, lo, hi}: more(cp, left, Bool.and(U32.is_le(lo, b), U32.is_le(b, hi)), b)

# --- the words
def shift(+i: U32) -> Nat:
  U32.to_nat(((i .&. 3 : U32) * 8 : U32))

def peek.of(+sh: Nat, r: Array<U32> & U32) -> Array<U32> & U32:
  (a, w) = r
  (a, U32.and(U32.shrn(w, sh), 255))

def peek(a: Array<U32>, +i: U32) -> Array<U32> & U32:
  peek.of(shift(i), Array.get(U32, a, (i >> 2n : U32)))

# where a run of octets ended: how many are left, the place, how many there were, the octet there
type Ran is Type:
  Ran{a: Array<U32>, n: Nat, i: U32, k: Nat, c: U32}

def plain(+c: U32) -> Bool:
  Bool.and(U32.is_lt(31, c), Bool.and(U32.is_lt(c, 128), Bool.and(U32.is_ne(c, 34), U32.is_ne(c, 92))))

type Mark is Type:
  Mark{a: Array<U32>, c: U32, go: Bool}

def mark.str(r: Array<U32> & U32) -> Mark:
  (a, +c) = r
  Mark{a, c, plain(c)}

def scan.str(n: Nat, m: Mark, +i: U32, k: Nat) -> Ran:
  match n m:
    case 0n Mark{a, _, _}: Ran{a, 0n, i, k, 0}
    case 1n+p Mark{a, c, False{}}: Ran{a, 1n+p, i, k, c}
    case 1n+p Mark{a, _, True{}}: scan.str(p, mark.str(peek(a, U32.add(i, 1))), U32.add(i, 1), 1n+k)

def other(+c: U32) -> Bool:
  Bool.and(U32.is_lt(c, 128), Bool.and(U32.is_lt(32, c), Bool.and(U32.is_ne(c, 44), Bool.and(U32.is_ne(c, 58), Bool.and(U32.is_ne(c, 125), Bool.and(U32.is_ne(c, 93), Bool.and(U32.is_ne(c, 34), Bool.and(U32.is_ne(c, 91), Bool.and(U32.is_ne(c, 123), U32.is_ne(c, 92))))))))))

def mark.word(r: Array<U32> & U32) -> Mark:
  (a, +c) = r
  Mark{a, c, other(c)}

def scan.word(n: Nat, m: Mark, +i: U32, k: Nat) -> Ran:
  match n m:
    case 0n Mark{a, _, _}: Ran{a, 0n, i, k, 0}
    case 1n+p Mark{a, c, False{}}: Ran{a, 1n+p, i, k, c}
    case 1n+p Mark{a, _, True{}}: scan.word(p, mark.word(peek(a, U32.add(i, 1))), U32.add(i, 1), 1n+k)

def cut(k: Nat, r: Array<U32> & U32, +i: U32, acc: String) -> Array<U32> & String:
  match k r:
    case 0n Tuple{a, _}: (a, acc)
    case 1n+p Tuple{a, c}: cut(p, peek(a, U32.sub(i, 1)), U32.sub(i, 1), SCon{Chr{c}, acc})

def text(k: Nat, a: Array<U32>, +i: U32) -> Array<U32> & String:
  cut(k, peek(a, U32.sub(i, 1)), U32.sub(i, 1), "")

# a run of plain octets onto the characters so far
type Held is Type:
  Held{a: Array<U32>, n: Nat, i: U32, buf: List<&2, Char>, c: U32}

def push(n: Nat, m: Mark, +i: U32, buf: List<&2, Char>) -> Held:
  match n m:
    case 0n Mark{a, _, _}: Held{a, 0n, i, buf, 0}
    case 1n+p Mark{a, c, False{}}: Held{a, 1n+p, i, buf, c}
    case 1n+p Mark{a, c, True{}}: push(p, mark.str(peek(a, U32.add(i, 1))), U32.add(i, 1), Chr{c} <> buf)

type Got is Type:
  Got{a: Array<U32>, n: Nat, i: U32, st: Utf, rd: R.Read}

def str.got(r: Array<U32> & String, n: Nat, i: U32, top: R.Top, more: List<&2, Parse.Frame>) -> Got:
  (a, txt) = r
  Got{a, n, i, Whole{}, R.put.str(txt, top, more)}

def str.hit(hit: Bool, a: Array<U32>, n: Nat, +i: U32, k: Nat, m: Nat, i0: U32, top: R.Top, more: List<&2, Parse.Frame>) -> Got:
  match hit:
    case True{}: str.got(text(k, a, i), n, U32.add(i, 1), top, more)
    case False{}: Got{a, m, i0, Whole{}, R.Read{Lex.Str{}, [], top, more}}

def str(r: Ran, m: Nat, i0: U32, top: R.Top, more: List<&2, Parse.Frame>) -> Got:
  match r:
    case Ran{a, 0n, i, _, _}: Got{a, 0n, i, Whole{}, R.bad()}
    case Ran{a, 1n+n, i, k, c}: str.hit(U32.is_eq(c, 34), a, n, i, k, m, i0, top, more)

def word.got(r: Array<U32> & String, n: Nat, i: U32, top: R.Top, more: List<&2, Parse.Frame>) -> Got:
  (a, txt) = r
  Got{a, n, i, Whole{}, R.put.word(R.word(txt), top, more)}

def word.hit(ascii: Bool, a: Array<U32>, n: Nat, +i: U32, k: Nat, m: Nat, i0: U32, c0: Char, top: R.Top, more: List<&2, Parse.Frame>) -> Got:
  match ascii:
    case True{}: word.got(text(k, a, i), n, i, top, more)
    case False{}: Got{a, m, i0, Whole{}, R.Read{Lex.Word{}, [c0], top, more}}

def word(r: Ran, m: Nat, i0: U32, c0: Char, top: R.Top, more: List<&2, Parse.Frame>) -> Got:
  Ran{a, n, i, k, c} = r
  word.hit(U32.is_lt(c, 128), a, n, i, k, m, i0, c0, top, more)

def slow.out(o: Out, a: Array<U32>, n: Nat, i: U32, rd: R.Read) -> Got:
  match o:
    case Out0{st}: Got{a, n, i, st, rd}
    case Out1{c, st}: Got{a, n, i, st, R.feed(c, rd)}
    case Out2{c, d, st}: Got{a, n, i, st, R.feed(d, R.feed(c, rd))}

def slow(r: Array<U32> & U32, n: Nat, i: U32, st: Utf, rd: R.Read) -> Got:
  (a, c) = r
  slow.out(step(st, c), a, n, U32.add(i, 1), rd)

def idle.at(cls: Lex.Class, ascii: Bool, a: Array<U32>, c: U32, +m: Nat, +i: U32, top: R.Top, more: List<&2, Parse.Frame>) -> Got:
  match cls ascii:
    case Lex.CPunct{t} _: Got{a, m, U32.add(i, 1), Whole{}, R.punct(t, top, more)}
    case Lex.CQuote{} _: str(scan.str(m, mark.str(peek(a, U32.add(i, 1))), U32.add(i, 1), 0n), m, U32.add(i, 1), top, more)
    case Lex.CSpace{} _: Got{a, m, U32.add(i, 1), Whole{}, R.idle(top, more)}
    case Lex.CBack{} _: Got{a, m, i, Whole{}, R.bad()}
    case Lex.COther{} True{}: word(scan.word(m, mark.word(peek(a, U32.add(i, 1))), U32.add(i, 1), 1n), m, U32.add(i, 1), Chr{c}, top, more)
    case Lex.COther{} False{}: slow((a, c), m, i, Whole{}, R.idle(top, more))

def idle(r: Array<U32> & U32, m: Nat, i: U32, top: R.Top, more: List<&2, Parse.Frame>) -> Got:
  (a, +c) = r
  idle.at(R.kind(c), U32.is_lt(c, 128), a, c, m, i, top, more)

def held(h: Held, top: R.Top, more: List<&2, Parse.Frame>) -> Got:
  match h:
    case Held{a, 0n, i, buf, _}: Got{a, 0n, i, Whole{}, R.Read{Lex.Str{}, buf, top, more}}
    case Held{a, 1n+n, i, buf, c}: slow((a, c), n, i, Whole{}, R.Read{Lex.Str{}, buf, top, more})

def ended(st: Utf, rd: R.Read) -> Maybe<&2, V.Json>:
  match st:
    case Whole{}: R.finish.word(rd)
    case _: R.finish.word(R.feed(Chr{65533}, rd))

def go(f: Nat, g: Got) -> Maybe<&2, V.Json>:
  match f g:
    case 0n _: None{}
    case 1n+p Got{_, _, _, _, R.Read{Lex.Bad{}, _, _, _}}: None{}
    case 1n+p Got{_, 0n, _, st, rd}: ended(st, rd)
    case 1n+p Got{a, 1n+m, +i, Whole{}, R.Read{Lex.Idle{}, _, top, more}}: go(p, idle(peek(a, i), m, i, top, more))
    case 1n+p Got{a, 1n+m, +i, Whole{}, R.Read{Lex.Str{}, buf, top, more}}: go(p, held(push(1n+m, mark.str(peek(a, i)), i, buf), top, more))
    case 1n+p Got{a, 1n+m, +i, st, rd}: go(p, slow(peek(a, i), m, i, st, rd))

def parse(+len: U32, a: Array<U32>) -> Maybe<&2, V.Json>:
  +n = U32.to_nat(len)
  go(1n+n, Got{a, n, 0, Whole{}, R.idle(R.Start{}, [])})
