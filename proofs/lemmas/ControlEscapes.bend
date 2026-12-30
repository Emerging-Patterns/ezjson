# a control's \u00XX escape: its two hex digits read off the control's bits
#
# print writes a code point below U+0020 as \u00 and the hex digits of its
# quotient and remainder by sixteen. Working those out for each of the 32
# controls is a long division for each, so division by sixteen is proved here,
# once, to only move bits; the digits then follow from four bits each, and
# what every proof needs to know of them is said once for all 32.
import Base
import ../../src/lex.bend as Lex
import ../../src/print.bend as Print
import ../../laws/defs/CursorAndNumberRules.bend as D1
import ../../laws/defs/GrammarDerivations.bend as D2
import ./ArrayLength.bend as M1
import ./LexemeOrder.bend as M2
import ./WellFormedCells.bend as M3
import ../../src/facts/words.bend as Words

# four bits, low bit first
type Nib is Data:
  Nib{b0: Bool, b1: Bool, b2: Bool, b3: Bool}

# four bits as a U32
def nib.u(nb: Nib) -> U32:
  match nb:
    case Nib{b0, b1, b2, b3}:
      U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, Word.zero(28n)}}}}}

# a word one bit longer over sixteen, from the shorter one's: the high bit of
# the remainder goes to the quotient
def six.up(-pp: Nat, a0: Bool, qn: Word(pp) & Nib) -> Word(1n+pp) & Nib:
  (qq, nb) = qn
  match nb:
    case Nib{b0, b1, b2, b3}:
      (WCon{b3, qq}, Nib{a0, b0, b1, b2})

# a word over sixteen, and its low four bits
def six(mm: Nat, aa: Word(mm)) -> Word(mm) & Nib:
  match mm aa:
    case 0n WNil{}:
      (WNil{}, Nib{False{}, False{}, False{}, False{}})
    case 1n+pp WCon{a0, hi}:
      six.up(pp, a0, six(pp, hi))

# the pair as division leaves it
def six.u(-pp: Nat, qn: Word(pp) & Nib) -> Word(pp) & U32:
  (qq, nb) = qn
  (qq, nib.u(nb))

# one step of the long division by sixteen moves one bit
def six.step(
  -pp: Nat,
  a0: Bool,
  qq: Word(pp),
  nb: Nib
) -> {U32.divmod.go.rec(pp, a0, 16, six.u(pp, (qq, nb))) == six.u(1n+pp, six.up(pp, a0, (qq, nb))) : Word(1n+pp) & U32}:
  match a0 nb:
    case _a0 Nib{_b0, _b1, _b2, False{}}:
      {==}
    case False{} Nib{False{}, False{}, False{}, True{}}:
      {==}
    case True{} Nib{False{}, False{}, False{}, True{}}:
      {==}
    case False{} Nib{True{}, False{}, False{}, True{}}:
      {==}
    case True{} Nib{True{}, False{}, False{}, True{}}:
      {==}
    case False{} Nib{False{}, True{}, False{}, True{}}:
      {==}
    case True{} Nib{False{}, True{}, False{}, True{}}:
      {==}
    case False{} Nib{True{}, True{}, False{}, True{}}:
      {==}
    case True{} Nib{True{}, True{}, False{}, True{}}:
      {==}
    case False{} Nib{False{}, False{}, True{}, True{}}:
      {==}
    case True{} Nib{False{}, False{}, True{}, True{}}:
      {==}
    case False{} Nib{True{}, False{}, True{}, True{}}:
      {==}
    case True{} Nib{True{}, False{}, True{}, True{}}:
      {==}
    case False{} Nib{False{}, True{}, True{}, True{}}:
      {==}
    case True{} Nib{False{}, True{}, True{}, True{}}:
      {==}
    case False{} Nib{True{}, True{}, True{}, True{}}:
      {==}
    case True{} Nib{True{}, True{}, True{}, True{}}:
      {==}

# the pair put together again
def six.eta(
  -pp: Nat,
  a0: Bool,
  qn: Word(pp) & Nib
) -> {U32.divmod.go.rec(pp, a0, 16, six.u(pp, qn)) == six.u(1n+pp, six.up(pp, a0, qn)) : Word(1n+pp) & U32}:
  (qq, nb) = qn
  six.step(pp, a0, qq, nb)

# the long division by sixteen moves the bits
def six.go(mm: Nat, aa: Word(mm)) -> {U32.divmod.go(mm, aa, 16) == six.u(mm, six(mm, aa)) : Word(mm) & U32}:
  match mm aa:
    case 0n WNil{}:
      {==}
    case 1n+(+pp) WCon{+a0, +hi}:
      Equal.trans(Word(1n+pp) & U32, U32.divmod.go.rec(pp, a0, 16, U32.divmod.go(pp, hi, 16)),
        U32.divmod.go.rec(pp, a0, 16, six.u(pp, six(pp, hi))), six.u(1n+pp, six.up(pp, a0, six(pp, hi))),
        Equal.cong(Word(pp) & U32, Word(1n+pp) & U32, zz => U32.divmod.go.rec(pp, a0, 16, zz),
          U32.divmod.go(pp, hi, 16), six.u(pp, six(pp, hi)), six.go(pp, hi)),
        six.eta(pp, a0, six(pp, hi)))

# a U32 over sixteen, read off its bits
def u.div16(uu: U32) -> U32:
  match uu:
    case U32{ww}:
      U32.div.fin(six.u(32n, six(32n, ww)))

# and its low four bits
def u.mod16(uu: U32) -> U32:
  match uu:
    case U32{ww}:
      U32.mod.fin(six.u(32n, six(32n, ww)))

# U32.div by sixteen is that
def div16(uu: U32) -> {U32.div(uu, 16) == u.div16(uu) : U32}:
  match uu:
    case U32{+ww}:
      Equal.cong(Word(32n) & U32, U32, zz => U32.div.fin(zz), U32.divmod.go(32n, ww, 16), six.u(32n, six(32n, ww)),
        six.go(32n, ww))

# and U32.mod
def mod16(uu: U32) -> {U32.mod(uu, 16) == u.mod16(uu) : U32}:
  match uu:
    case U32{+ww}:
      Equal.cong(Word(32n) & U32, U32, zz => U32.mod.fin(zz), U32.divmod.go(32n, ww, 16), six.u(32n, six(32n, ww)),
        six.go(32n, ww))

# the control of a high bit and four low ones
def ctl.u(b4: Bool, nb: Nib) -> U32:
  match nb:
    case Nib{b0, b1, b2, b3}:
      U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{False{}, M3.zw(26n)}}}}}}}

# the high digit's four bits
def hi.nib(b4: Bool) -> Nib:
  Nib{b4, False{}, False{}, False{}}

# a claim for every control, with its quotient and remainder by sixteen
def ctl.Low(PP: U32 -> U32 -> U32 -> Type) -> Type:
  @b4: Bool -> @nb: Nib -> PP(ctl.u(b4, nb), nib.u(hi.nib(b4)), nib.u(nb))

# a control's quotient and remainder are those bits
def ctl.div(
  -PP: U32 -> U32 -> U32 -> Type,
  +b0: Bool,
  +b1: Bool,
  +b2: Bool,
  +b3: Bool,
  +b4: Bool,
  low: ctl.Low(PP)
) -> PP(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{False{}, M3.zw(26n)}}}}}}},
  U32.div(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{False{}, M3.zw(26n)}}}}}}}, 16),
  U32.mod(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{False{}, M3.zw(26n)}}}}}}}, 16)):
  +uu = {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{False{}, M3.zw(26n)}}}}}}} : U32}
  %Equal.sym(U32, U32.div(uu, 16), u.div16(uu), div16(uu)) : PP(uu, _, U32.mod(uu, 16))
  %Equal.sym(U32, U32.mod(uu, 16), u.mod16(uu), mod16(uu)) : PP(uu, u.div16(uu), _)
  low(b4, Nib{b0, b1, b2, b3})

# no word is below zero
def rest_lt(+rest: Word(26n), ec: {Word.cmp(26n, rest, M3.zw(26n)) == LT{} : Cmp}) -> Empty:
  +cc = {Word.cmp(26n, rest, M3.zw(26n)) : Cmp}
  M1.true_false(Equal.trans(Bool, True{}, Cmp.is_lt(cc), False{}, Equal.sym(Bool, Cmp.is_lt(cc), True{},
    Equal.cong(Cmp, Bool, xx => Cmp.is_lt(xx), cc, LT{}, ec)), M3.zw_nlt(26n, rest)))

# below U+0020, bit 5 and the bits above it are zero
def ctl.top(
  cc: Cmp,
  b5: Bool,
  +rest: Word(26n),
  ec: {Word.cmp(26n, rest, M3.zw(26n)) == cc : Cmp},
  h_lt: {Cmp.is_lt(Word.cmp.fin(b5, True{}, cc)) == True{} : Bool}
) -> {WCon{False{}, M3.zw(26n)} == WCon{b5, rest} : Word(27n)}:
  match cc b5:
    case EQ{} False{}:
      Equal.cong(Word(26n), Word(27n), zz => WCon{False{}, zz}, M3.zw(26n), rest, Equal.sym(Word(26n), rest,
        M3.zw(26n), Words.weq(26n, rest, M3.zw(26n), Equal.cong(Cmp, Bool, xx => Cmp.is_eq(xx),
        Word.cmp(26n, rest, M3.zw(26n)), EQ{}, ec))))
    case EQ{} True{}:
      Empty.absurd({WCon{False{}, M3.zw(26n)} == WCon{True{}, rest} : Word(27n)}, M2.false_true(h_lt))
    case GT{} False{}:
      Empty.absurd({WCon{False{}, M3.zw(26n)} == WCon{False{}, rest} : Word(27n)}, M2.false_true(h_lt))
    case GT{} True{}:
      Empty.absurd({WCon{False{}, M3.zw(26n)} == WCon{True{}, rest} : Word(27n)}, M2.false_true(h_lt))
    case LT{} False{}:
      Empty.absurd({WCon{False{}, M3.zw(26n)} == WCon{False{}, rest} : Word(27n)}, rest_lt(rest, ec))
    case LT{} True{}:
      Empty.absurd({WCon{False{}, M3.zw(26n)} == WCon{True{}, rest} : Word(27n)}, rest_lt(rest, ec))

# so what holds of the 32 controls, their quotients and their remainders by
# sixteen, holds of every code point below U+0020
def ctl.all(
  -PP: U32 -> U32 -> U32 -> Type,
  uu: U32,
  h_lt: {U32.is_lt(uu, 32) == True{} : Bool},
  low: ctl.Low(PP)
) -> PP(uu, U32.div(uu, 16), U32.mod(uu, 16)):
  match uu:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, +rest}}}}}}}:
      +c5 = Word.cmp.fin(b5, True{}, Word.cmp(26n, rest, M3.zw(26n)))
      +c4 = Word.cmp.fin(b4, False{}, c5)
      +c3 = Word.cmp.fin(b3, False{}, c4)
      +c2 = Word.cmp.fin(b2, False{}, c3)
      +c1 = Word.cmp.fin(b1, False{}, c2)
      h5 = M3.lt_up(b4, c5, M3.lt_up(b3, c4, M3.lt_up(b2, c3, M3.lt_up(b1, c2, M3.lt_up(b0, c1, h_lt)))))
      et = ctl.top(Word.cmp(26n, rest, M3.zw(26n)), b5, rest, {==}, h5)
      %et : PP(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, _}}}}}},
        U32.div(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, _}}}}}}, 16),
        U32.mod(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, _}}}}}}, 16))
      ctl.div(PP, b0, b1, b2, b3, b4, low)

# the digit print writes for four bits is a hex digit
def dig.ok(nb: Nib) -> {D2.hexd(Print.escape.nib(nib.u(nb))) == True{} : Bool}:
  match nb:
    case Nib{False{}, False{}, False{}, False{}}:
      {==}
    case Nib{False{}, False{}, False{}, True{}}:
      {==}
    case Nib{False{}, False{}, True{}, False{}}:
      {==}
    case Nib{False{}, False{}, True{}, True{}}:
      {==}
    case Nib{False{}, True{}, False{}, False{}}:
      {==}
    case Nib{False{}, True{}, False{}, True{}}:
      {==}
    case Nib{False{}, True{}, True{}, False{}}:
      {==}
    case Nib{False{}, True{}, True{}, True{}}:
      {==}
    case Nib{True{}, False{}, False{}, False{}}:
      {==}
    case Nib{True{}, False{}, False{}, True{}}:
      {==}
    case Nib{True{}, False{}, True{}, False{}}:
      {==}
    case Nib{True{}, False{}, True{}, True{}}:
      {==}
    case Nib{True{}, True{}, False{}, False{}}:
      {==}
    case Nib{True{}, True{}, False{}, True{}}:
      {==}
    case Nib{True{}, True{}, True{}, False{}}:
      {==}
    case Nib{True{}, True{}, True{}, True{}}:
      {==}

# and its value is the four bits
def dig.val(nb: Nib) -> {D2.hexv(Print.escape.nib(nib.u(nb))) == nib.u(nb) : U32}:
  match nb:
    case Nib{False{}, False{}, False{}, False{}}:
      {==}
    case Nib{False{}, False{}, False{}, True{}}:
      {==}
    case Nib{False{}, False{}, True{}, False{}}:
      {==}
    case Nib{False{}, False{}, True{}, True{}}:
      {==}
    case Nib{False{}, True{}, False{}, False{}}:
      {==}
    case Nib{False{}, True{}, False{}, True{}}:
      {==}
    case Nib{False{}, True{}, True{}, False{}}:
      {==}
    case Nib{False{}, True{}, True{}, True{}}:
      {==}
    case Nib{True{}, False{}, False{}, False{}}:
      {==}
    case Nib{True{}, False{}, False{}, True{}}:
      {==}
    case Nib{True{}, False{}, True{}, False{}}:
      {==}
    case Nib{True{}, False{}, True{}, True{}}:
      {==}
    case Nib{True{}, True{}, False{}, False{}}:
      {==}
    case Nib{True{}, True{}, False{}, True{}}:
      {==}
    case Nib{True{}, True{}, True{}, False{}}:
      {==}
    case Nib{True{}, True{}, True{}, True{}}:
      {==}

# sixteen times the high digit's value, after two zeros
def val.hi(
  b4: Bool
) -> {(D2.hex.acc(D2.hex.acc(D2.hex.acc(0, '0'), '0'), Print.escape.nib(nib.u(hi.nib(b4)))) * 16 : U32)
  == ctl.u(b4, Nib{False{}, False{}, False{}, False{}}) : U32}:
  match b4:
    case False{}:
      {==}
    case True{}:
      {==}

# plus the low digit's is the control
def val.add(
  b4: Bool,
  nb: Nib
) -> {(ctl.u(b4, Nib{False{}, False{}, False{}, False{}}) + nib.u(nb) : U32) == ctl.u(b4, nb) : U32}:
  match b4 nb:
    case False{} Nib{False{}, False{}, False{}, False{}}:
      {==}
    case False{} Nib{False{}, False{}, False{}, True{}}:
      {==}
    case False{} Nib{False{}, False{}, True{}, False{}}:
      {==}
    case False{} Nib{False{}, False{}, True{}, True{}}:
      {==}
    case False{} Nib{False{}, True{}, False{}, False{}}:
      {==}
    case False{} Nib{False{}, True{}, False{}, True{}}:
      {==}
    case False{} Nib{False{}, True{}, True{}, False{}}:
      {==}
    case False{} Nib{False{}, True{}, True{}, True{}}:
      {==}
    case False{} Nib{True{}, False{}, False{}, False{}}:
      {==}
    case False{} Nib{True{}, False{}, False{}, True{}}:
      {==}
    case False{} Nib{True{}, False{}, True{}, False{}}:
      {==}
    case False{} Nib{True{}, False{}, True{}, True{}}:
      {==}
    case False{} Nib{True{}, True{}, False{}, False{}}:
      {==}
    case False{} Nib{True{}, True{}, False{}, True{}}:
      {==}
    case False{} Nib{True{}, True{}, True{}, False{}}:
      {==}
    case False{} Nib{True{}, True{}, True{}, True{}}:
      {==}
    case True{} Nib{False{}, False{}, False{}, False{}}:
      {==}
    case True{} Nib{False{}, False{}, False{}, True{}}:
      {==}
    case True{} Nib{False{}, False{}, True{}, False{}}:
      {==}
    case True{} Nib{False{}, False{}, True{}, True{}}:
      {==}
    case True{} Nib{False{}, True{}, False{}, False{}}:
      {==}
    case True{} Nib{False{}, True{}, False{}, True{}}:
      {==}
    case True{} Nib{False{}, True{}, True{}, False{}}:
      {==}
    case True{} Nib{False{}, True{}, True{}, True{}}:
      {==}
    case True{} Nib{True{}, False{}, False{}, False{}}:
      {==}
    case True{} Nib{True{}, False{}, False{}, True{}}:
      {==}
    case True{} Nib{True{}, False{}, True{}, False{}}:
      {==}
    case True{} Nib{True{}, False{}, True{}, True{}}:
      {==}
    case True{} Nib{True{}, True{}, False{}, False{}}:
      {==}
    case True{} Nib{True{}, True{}, False{}, True{}}:
      {==}
    case True{} Nib{True{}, True{}, True{}, False{}}:
      {==}
    case True{} Nib{True{}, True{}, True{}, True{}}:
      {==}

# the four digits print writes for a control spell the control
def val(
  +b4: Bool,
  +nb: Nib
) -> {D2.hex4('0', '0', Print.escape.nib(nib.u(hi.nib(b4))), Print.escape.nib(nib.u(nb))) == ctl.u(b4, nb) : U32}:
  +hh = {(D2.hex.acc(D2.hex.acc(D2.hex.acc(0, '0'), '0'), Print.escape.nib(nib.u(hi.nib(b4)))) * 16 : U32) : U32}
  +h0 = {ctl.u(b4, Nib{False{}, False{}, False{}, False{}}) : U32}
  %Equal.sym(U32, D2.hexv(Print.escape.nib(nib.u(nb))), nib.u(nb), dig.val(nb)) :
    {(hh + _ : U32) == ctl.u(b4, nb) : U32}
  %Equal.sym(U32, hh, h0, val.hi(b4)) : {(_ + nib.u(nb) : U32) == ctl.u(b4, nb) : U32}
  val.add(b4, nb)

# the code point of a control's bits is no surrogate to the lexer
def sur(b4: Bool, nb: Nib) -> {Lex.unicode.sur(ctl.u(b4, nb)) == Lex.SOk{} : Lex.Sur}:
  match nb:
    case Nib{_b0, _b1, _b2, _b3}:
      {==}

# nor to the grammar
def non_sur(b4: Bool, nb: Nib) -> {D2.non_sur(ctl.u(b4, nb)) == True{} : Bool}:
  match nb:
    case Nib{_b0, _b1, _b2, _b3}:
      {==}

# the first digit of a control's escape is a hex digit
def ctl.hi(
  uu: U32,
  h_lt: {U32.is_lt(uu, 32) == True{} : Bool}
) -> {D2.hexd(Print.escape.nib(U32.div(uu, 16))) == True{} : Bool}:
  ctl.all(_uu => qq => _rr => {D2.hexd(Print.escape.nib(qq)) == True{} : Bool}, uu, h_lt,
    b4 => _nb => dig.ok(hi.nib(b4)))

# so is the second
def ctl.lo(
  uu: U32,
  h_lt: {U32.is_lt(uu, 32) == True{} : Bool}
) -> {D2.hexd(Print.escape.nib(U32.mod(uu, 16))) == True{} : Bool}:
  ctl.all(_uu => _qq => rr => {D2.hexd(Print.escape.nib(rr)) == True{} : Bool}, uu, h_lt, _b4 => nb => dig.ok(nb))

# after two zeros they spell the control
def ctl.val(
  uu: U32,
  h_lt: {U32.is_lt(uu, 32) == True{} : Bool}
) -> {D2.hex4('0', '0', Print.escape.nib(U32.div(uu, 16)), Print.escape.nib(U32.mod(uu, 16))) == uu : U32}:
  ctl.all(vv => qq => rr => {D2.hex4('0', '0', Print.escape.nib(qq), Print.escape.nib(rr)) == vv : U32}, uu, h_lt,
    b4 => nb => val(b4, nb))

# and no control is a surrogate: the lexer keeps it as it is
def ctl.sur(uu: U32, h_lt: {U32.is_lt(uu, 32) == True{} : Bool}) -> {Lex.unicode.sur(uu) == Lex.SOk{} : Lex.Sur}:
  ctl.all(vv => _qq => _rr => {Lex.unicode.sur(vv) == Lex.SOk{} : Lex.Sur}, uu, h_lt, b4 => nb => sur(b4, nb))

# as the grammar says too
def ctl.non_sur(uu: U32, h_lt: {U32.is_lt(uu, 32) == True{} : Bool}) -> {D2.non_sur(uu) == True{} : Bool}:
  ctl.all(vv => _qq => _rr => {D2.non_sur(vv) == True{} : Bool}, uu, h_lt, b4 => nb => non_sur(b4, nb))
