# a high surrogate's escape with no low one after it, read as U+FFFD
import Base
import ../../src/lex.bend as Lex
import ../../laws/defs/GrammarDerivations.bend as D2
import ./ArrayLength.bend as M1
import ./CharacterClasses.bend as M2
import ./CharacterScan.bend as M3
import ./LexemeOrder.bend as M4

# whether a \u code point is a low surrogate
def is_slo(k: Lex.Sur) -> Bool:
  match k:
    case Lex.SOk{}:
      False{}
    case Lex.SHi{}:
      False{}
    case Lex.SLo{}:
      True{}

# a character by its class, after a high surrogate's escape
law hi_char.at:
  for cls: Lex.Class
  for +uu: U32
  for ecls: {Lex.classify(Chr{uu}) == cls : Lex.Class}
  for e92: {U32.is_eq(uu, 92) == False{} : Bool}
  for +hi: U32
  for +bf: List<&2, Char>
  for +tk: List<&2, Lex.Tok>
  {Lex.step(Lex.Hi{hi}, cls, Chr{uu}, bf, tk) == Lex.step(Lex.Str{}, cls, Chr{uu}, D2.lone() <> bf, tk) : Lex.Lex}

def hi_char.at(cls, uu, ecls, e92, hi, bf, tk):
  match cls:
    case Lex.CPunct{_}:
      {==}
    case Lex.CQuote{}:
      {==}
    case Lex.CSpace{}:
      {==}
    case Lex.COther{}:
      {==}
    case Lex.CBack{}:
      Empty.absurd({Lex.step(Lex.Hi{hi}, Lex.CBack{}, Chr{uu}, bf, tk) == Lex.step(Lex.Str{}, Lex.CBack{}, Chr{uu},
        D2.lone() <> bf, tk) : Lex.Lex}, M4.false_true(Equal.trans(Bool, False{}, U32.is_eq(uu, 92), True{},
          Equal.sym(Bool, U32.is_eq(uu, 92), False{}, e92),
          Equal.cong(U32, Bool, xx => U32.is_eq(xx, 92), uu, 92, M2.cls_back(Chr{uu}, ecls)))))

# a character that is no backslash, after a high surrogate's escape, is read
# as after U+FFFD
def hi_char(
  +uu: U32,
  e92: {U32.is_eq(uu, 92) == False{} : Bool},
  +hi: U32,
  +bf: List<&2, Char>,
  +tk: List<&2, Lex.Tok>
) -> {Lex.feed(Chr{uu}, Lex.Lex{Lex.Hi{hi}, bf, tk}) == Lex.feed(Chr{uu}, Lex.Lex{Lex.Str{}, D2.lone() <> bf,
  tk}) : Lex.Lex}:
  hi_char.at(Lex.classify(Chr{uu}), uu, {==}, e92, hi, bf, tk)

# an escape's character other than `u`, after a high surrogate's escape, is
# read as after U+FFFD
def hi_esc(
  +uu: U32,
  eu: {U32.is_eq(uu, 117) == False{} : Bool},
  +hi: U32,
  +bf: List<&2, Char>,
  +tk: List<&2, Lex.Tok>
) -> {Lex.feed(Chr{uu}, Lex.Lex{Lex.HiEsc{hi}, bf, tk}) == Lex.feed(Chr{uu}, Lex.Lex{Lex.Esc{}, D2.lone() <> bf,
  tk}) : Lex.Lex}:
  es = Equal.sym(Bool, U32.is_eq(uu, 117), False{}, eu)
  %es : {Lex.step.hiesc.go(Chr{uu}, hi, bf, tk, _) == Lex.escape.go(Chr{uu}, D2.lone() <> bf, tk, _) : Lex.Lex}
  {==}

# a \u escape of no low surrogate, after a high one's, is read as after U+FFFD
law low_other:
  for key: Lex.Sur
  for +cp: U32
  for +hi: U32
  for +bf: List<&2, Char>
  for +tk: List<&2, Lex.Tok>
  for h: {is_slo(key) == False{} : Bool}
  {Lex.unicode.low.end.go(cp, hi, bf, tk, key) == Lex.unicode.end.go(cp, D2.lone() <> bf, tk, key) : Lex.Lex}

def low_other(key, cp, hi, bf, tk, h):
  match key:
    case Lex.SOk{}:
      {==}
    case Lex.SHi{}:
      {==}
    case Lex.SLo{}:
      Empty.absurd({Lex.unicode.low.end.go(cp, hi, bf, tk, Lex.SLo{}) == Lex.unicode.end.go(cp, D2.lone() <> bf, tk,
        Lex.SLo{}) : Lex.Lex}, M1.true_false(h))

# its four hex digits
def hi_digits(
  +aa: Char,
  +bb: Char,
  +cc: Char,
  +dd: Char,
  +h: {M3.quad(aa, bb, cc, dd) == True{} : Bool},
  +key: Lex.Sur,
  +ek: {Lex.unicode.sur(D2.hex4(aa, bb, cc, dd)) == key : Lex.Sur},
  h_k: {is_slo(key) == False{} : Bool},
  +hi: U32,
  +bf: List<&2, Char>
) -> {Lex.feed(dd, Lex.feed(cc, Lex.feed(bb, Lex.feed(aa, Lex.Lex{Lex.Lo{3n, 0, hi}, bf, []}))))
  == Lex.feed(dd, Lex.feed(cc, Lex.feed(bb, Lex.feed(aa, Lex.Lex{Lex.Uni{3n, 0}, D2.lone() <> bf, []}))))
  : Lex.Lex}:
  +cp = {D2.hex4(aa, bb, cc, dd) : U32}
  +buf = {D2.lone() <> bf : List<&2, Char>}
  +low = {Lex.feed(dd, Lex.feed(cc, Lex.feed(bb, Lex.feed(aa, Lex.Lex{Lex.Lo{3n, 0, hi}, bf, []})))) : Lex.Lex}
  +uni = {Lex.feed(dd, Lex.feed(cc, Lex.feed(bb, Lex.feed(aa, Lex.Lex{Lex.Uni{3n, 0}, buf, []})))) : Lex.Lex}
  +h1 = {M3.quad_1(aa, bb, cc, dd, h) : {D2.hexd(aa) == True{} : Bool}}
  +h2 = {M3.quad_2(aa, bb, cc, dd, h) : {D2.hexd(bb) == True{} : Bool}}
  +h3 = {M3.quad_3(aa, bb, cc, dd, h) : {D2.hexd(cc) == True{} : Bool}}
  +h4 = {M3.quad_4(aa, bb, cc, dd, h) : {D2.hexd(dd) == True{} : Bool}}
  Equal.trans(Lex.Lex, low, Lex.unicode.low.end(cp, hi, bf, []), uni,
    M3.l4_feed(aa, bb, cc, dd, hi, bf, h1, h2, h3, h4),
    Equal.trans(Lex.Lex, Lex.unicode.low.end(cp, hi, bf, []), Lex.unicode.low.end.go(cp, hi, bf, [], key), uni,
      Equal.cong(Lex.Sur, Lex.Lex, zz => Lex.unicode.low.end.go(cp, hi, bf, [], zz), Lex.unicode.sur(cp), key, ek),
      Equal.trans(Lex.Lex, Lex.unicode.low.end.go(cp, hi, bf, [], key), Lex.unicode.end.go(cp, buf, [], key), uni,
        low_other(key, cp, hi, bf, [], h_k),
        Equal.trans(Lex.Lex, Lex.unicode.end.go(cp, buf, [], key), Lex.unicode.end(cp, buf, []), uni,
          Equal.cong(Lex.Sur, Lex.Lex, zz => Lex.unicode.end.go(cp, buf, [], zz), key, Lex.unicode.sur(cp),
            Equal.sym(Lex.Sur, Lex.unicode.sur(cp), key, ek)),
          Equal.sym(Lex.Lex, uni, Lex.unicode.end(cp, buf, []),
            M3.u4_feed(aa, bb, cc, dd, buf, h1, h2, h3, h4))))))
