# proofs of laws/WholeNumbersReadBack.bend
import Base
import ../src/facts.bend as Facts
import ../src/value.bend as V
import ../main.bend as Ezjson
import ../laws/AsU32ReadsPlainDigits.bend as L1
import ../laws/NumOkIsNumberRule.bend as L2
import ../laws/WholeNumbersReadBack.bend as Laws
import ../laws/defs/CursorAndNumberRules.bend as D1
import ../laws/defs/Digit.bend as D2
import ./AsU32ReadsPlainDigits.bend as P1
import ./NumOkIsNumberRule.bend as _P2
import ./lemmas/LexemeOrder.bend as M2
import ./lemmas/NatArithmetic.bend as M3
import ./lemmas/WellFormedCells.bend as M5
import ../src/facts/words.bend as Words

def Laws.nat_written(nn):
  Facts.num_whole(nn)

def Laws.minus_written(nn):
  Facts.num_below(nn)

# --- ten divisions by ten leave nothing of a U32 ---

# a U32's tens and ones put together again
def whole(+nn: U32) -> Nat:
  Nat.add(Nat.mul(U32.to_nat(U32.div(nn, 10)), 10n), U32.to_nat(U32.mod(nn, 10)))

# a U32 divided by ten as often as that
def tenths(times: Nat, nn: U32) -> U32:
  match times:
    case 0n:
      nn
    case 1n+less:
      tenths(less, U32.div(nn, 10))

# ten of one number and a digit are at most ten of another and a digit only
# when the first number is at most the other
law tens_order:
  for aa: Nat
  for bb: Nat
  for +ra: Nat
  for +rb: Nat
  for hb: {Nat.is_lt(rb, 10n) == True{} : Bool}
  for hh: {Nat.is_lt(Nat.add(Nat.mul(aa, 10n), ra), 1n+Nat.add(Nat.mul(bb, 10n), rb)) == True{} : Bool}
  {Nat.is_lt(aa, 1n+bb) == True{} : Bool}

def tens_order(aa, bb, ra, rb, hb, hh):
  match aa bb:
    case 0n _:
      {==}
    case 1n+(+ap) 0n:
      Empty.absurd({Nat.is_lt(1n+ap, 1n) == True{} : Bool}, Facts.none_below(Nat.add(Nat.mul(ap, 10n), ra),
        Facts.less_then(10n+Nat.add(Nat.mul(ap, 10n), ra), rb, 10n, hh, hb)))
    case 1n+ap 1n+bp:
      tens_order(ap, bp, ra, rb, hb, hh)

# division by ten keeps the order
law div_order:
  for +uu: Unit
  for +aa: U32
  for +bb: U32
  for hh: {Nat.is_lt(U32.to_nat(aa), 1n+U32.to_nat(bb)) == True{} : Bool}
  {Nat.is_lt(U32.to_nat(U32.div(aa, 10)), 1n+U32.to_nat(U32.div(bb, 10))) == True{} : Bool}

def div_order(uu, aa, bb, hh):
  tens_order(U32.to_nat(U32.div(aa, 10)), U32.to_nat(U32.div(bb, 10)), U32.to_nat(U32.mod(aa, 10)),
    U32.to_nat(U32.mod(bb, 10)), P1.u_mod(uu, bb),
    Equal.trans(Bool, Nat.is_lt(whole(aa), 1n+whole(bb)), Nat.is_lt(U32.to_nat(aa), 1n+whole(bb)), True{},
      Equal.cong(Nat, Bool, xx => Nat.is_lt(xx, 1n+whole(bb)), whole(aa), U32.to_nat(aa), P1.u_div(uu, aa)),
      Equal.trans(Bool, Nat.is_lt(U32.to_nat(aa), 1n+whole(bb)), Nat.is_lt(U32.to_nat(aa), 1n+U32.to_nat(bb)), True{},
        Equal.cong(Nat, Bool, xx => Nat.is_lt(U32.to_nat(aa), 1n+xx), whole(bb), U32.to_nat(bb), P1.u_div(uu, bb)),
        hh)))

# and so do more of them
law tenths_order:
  for +uu: Unit
  for times: Nat
  for +aa: U32
  for +bb: U32
  for hh: {Nat.is_lt(U32.to_nat(aa), 1n+U32.to_nat(bb)) == True{} : Bool}
  {Nat.is_lt(U32.to_nat(tenths(times, aa)), 1n+U32.to_nat(tenths(times, bb))) == True{} : Bool}

def tenths_order(uu, times, aa, bb, hh):
  match times:
    case 0n:
      hh
    case 1n+less:
      tenths_order(uu, less, U32.div(aa, 10), U32.div(bb, 10), div_order(uu, aa, bb, hh))

# the word whose bits are all 1
def ones(nn: Nat) -> Word(nn):
  match nn:
    case 0n:
      WNil{}
    case 1n+pp:
      WCon{True{}, ones(pp)}

# no word is above it
law ones_top:
  for +nn: Nat
  for ww: Word(nn)
  {Nat.is_lt(Word.to_nat(nn, ww), 1n+Word.to_nat(nn, ones(nn))) == True{} : Bool}

def ones_top(nn, ww):
  match nn:
    case 0n:
      match ww:
        case WNil{}:
          {==}
    case 1n+(+pp):
      match ww:
        case WCon{False{}, +tt}:
          M3.nat_lt_dbl(Word.to_nat(pp, tt), 1n+Word.to_nat(pp, ones(pp)), ones_top(pp, tt))
        case WCon{True{}, +tt}:
          M3.nat_lt_dbl1(Word.to_nat(pp, tt), 1n+Word.to_nat(pp, ones(pp)), ones_top(pp, tt))

# below 1 is 0
law below_one:
  for nn: Nat
  for hh: {Nat.is_lt(nn, 1n) == True{} : Bool}
  {nn == 0n : Nat}

def below_one(nn, hh):
  match nn:
    case 0n:
      {==}
    case 1n+np:
      Empty.absurd({1n+np == 0n : Nat}, Facts.none_below(np, hh))

# a U32 whose value is less than 1 is 0
law only_zero:
  for +nn: U32
  for hh: {Nat.is_lt(U32.to_nat(nn), 1n) == True{} : Bool}
  {nn == 0 : U32}

def only_zero(nn, hh):
  L1.u32_nat_inj(nn, 0, below_one(U32.to_nat(nn), hh))

# that word, named through uu so that its value is not worked out
def ones_u(nn: Nat, uu: Unit) -> Word(nn):
  match uu:
    case Unit{}:
      ones(nn)

# ones_top, with that word named through uu
law ones_top_u:
  for +nn: Nat
  for uu: Unit
  for ww: Word(nn)
  {Nat.is_lt(Word.to_nat(nn, ww), 1n+Word.to_nat(nn, ones_u(nn, uu))) == True{} : Bool}

def ones_top_u(nn, uu, ww):
  match uu:
    case Unit{}:
      ones_top(nn, ww)

# the largest U32
def top(uu: Unit) -> U32:
  U32{ones_u(32n, uu)}

# ten divisions leave nothing of the largest U32
law top_end:
  for uu: Unit
  {tenths(10n, top(uu)) == 0 : U32}

def top_end(uu):
  match uu:
    case Unit{}:
      {==}

# so they leave nothing of any
law tenths_end:
  for +uu: Unit
  for nn: U32
  {tenths(10n, nn) == 0 : U32}

def tenths_end(uu, nn):
  match nn:
    case U32{+ww}:
      only_zero(tenths(10n, U32{ww}), Equal.trans(Bool, Nat.is_lt(U32.to_nat(tenths(10n, U32{ww})), 1n+U32.to_nat(0)),
        Nat.is_lt(U32.to_nat(tenths(10n, U32{ww})), 1n+U32.to_nat(tenths(10n, top(uu)))), True{},
        Equal.cong(U32, Bool, xx => Nat.is_lt(U32.to_nat(tenths(10n, U32{ww})), 1n+U32.to_nat(xx)), 0,
          tenths(10n, top(uu)), Equal.sym(U32, tenths(10n, top(uu)), 0, top_end(uu))),
        tenths_order(uu, 10n, U32{ww}, top(uu), ones_top_u(32n, uu, ww))))

# --- the digits of a U32 ---

# the character U32.show writes for what a division by ten leaves
def last(nn: U32) -> Char:
  Chr{U32.add(48, U32.mod(nn, 10))}

# the character of a digit
def digit(ones: Nat) -> Char:
  Chr{U32.from_nat(Nat.add(48n, ones))}

# the one is the other, once the digit's value is known
law last_digit_at:
  for +rr: U32
  for ones: Nat
  for ee: {U32.to_nat(rr) == ones : Nat}
  for hh: {Nat.is_lt(ones, 10n) == True{} : Bool}
  {Chr{U32.add(48, rr)} == digit(ones) : Char}

def last_digit_at(rr, ones, ee, hh):
  match ones:
    case 0n:
      Equal.cong(U32, Char, xx => Chr{U32.add(48, xx)}, rr, 0, L1.u32_nat_inj(rr, 0, ee))
    case 1n:
      Equal.cong(U32, Char, xx => Chr{U32.add(48, xx)}, rr, 1, L1.u32_nat_inj(rr, 1, ee))
    case 2n:
      Equal.cong(U32, Char, xx => Chr{U32.add(48, xx)}, rr, 2, L1.u32_nat_inj(rr, 2, ee))
    case 3n:
      Equal.cong(U32, Char, xx => Chr{U32.add(48, xx)}, rr, 3, L1.u32_nat_inj(rr, 3, ee))
    case 4n:
      Equal.cong(U32, Char, xx => Chr{U32.add(48, xx)}, rr, 4, L1.u32_nat_inj(rr, 4, ee))
    case 5n:
      Equal.cong(U32, Char, xx => Chr{U32.add(48, xx)}, rr, 5, L1.u32_nat_inj(rr, 5, ee))
    case 6n:
      Equal.cong(U32, Char, xx => Chr{U32.add(48, xx)}, rr, 6, L1.u32_nat_inj(rr, 6, ee))
    case 7n:
      Equal.cong(U32, Char, xx => Chr{U32.add(48, xx)}, rr, 7, L1.u32_nat_inj(rr, 7, ee))
    case 8n:
      Equal.cong(U32, Char, xx => Chr{U32.add(48, xx)}, rr, 8, L1.u32_nat_inj(rr, 8, ee))
    case 9n:
      Equal.cong(U32, Char, xx => Chr{U32.add(48, xx)}, rr, 9, L1.u32_nat_inj(rr, 9, ee))
    case 10n+(+more):
      Empty.absurd({Chr{U32.add(48, rr)} == digit(10n+more) : Char}, Facts.none_below(more, hh))

law last_digit:
  for +uu: Unit
  for +nn: U32
  {last(nn) == digit(U32.to_nat(U32.mod(nn, 10))) : Char}

def last_digit(uu, nn):
  last_digit_at(U32.mod(nn, 10), U32.to_nat(U32.mod(nn, 10)), {==}, P1.u_mod(uu, nn))

# a digit's character is one of the ten
law digit_is:
  for ones: Nat
  for hh: {Nat.is_lt(ones, 10n) == True{} : Bool}
  {D2.digit(digit(ones)) == True{} : Bool}

def digit_is(ones, hh):
  match ones:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n:
      {==}
    case 10n+(+more):
      Empty.absurd({D2.digit(digit(10n+more)) == True{} : Bool}, Facts.none_below(more, hh))

# and its code point less 48 is the digit
law digit_value:
  for ones: Nat
  for hh: {Nat.is_lt(ones, 10n) == True{} : Bool}
  {Nat.sub(U32.to_nat(Char.to_u32(digit(ones))), 48n) == ones : Nat}

def digit_value(ones, hh):
  match ones:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n:
      {==}
    case 10n+(+more):
      Empty.absurd({Nat.sub(U32.to_nat(Char.to_u32(digit(10n+more))), 48n) == 10n+more : Nat},
        Facts.none_below(more, hh))

# ten of the quotient and the last digit are the number
law ten_and_last:
  for +uu: Unit
  for +nn: U32
  {Nat.add(Nat.mul(U32.to_nat(U32.div(nn, 10)), 10n), Nat.sub(U32.to_nat(Char.to_u32(last(nn))), 48n))
    == U32.to_nat(nn) : Nat}

def ten_and_last(uu, nn):
  Equal.trans(Nat, Nat.add(Nat.mul(U32.to_nat(U32.div(nn, 10)), 10n), Nat.sub(U32.to_nat(Char.to_u32(last(nn))), 48n)),
    whole(nn), U32.to_nat(nn),
    Equal.cong(Nat, Nat, xx => Nat.add(Nat.mul(U32.to_nat(U32.div(nn, 10)), 10n), xx),
      Nat.sub(U32.to_nat(Char.to_u32(last(nn))), 48n), U32.to_nat(U32.mod(nn, 10)),
      Equal.trans(Nat, Nat.sub(U32.to_nat(Char.to_u32(last(nn))), 48n),
        Nat.sub(U32.to_nat(Char.to_u32(digit(U32.to_nat(U32.mod(nn, 10))))), 48n), U32.to_nat(U32.mod(nn, 10)),
        Equal.cong(Char, Nat, xx => Nat.sub(U32.to_nat(Char.to_u32(xx)), 48n), last(nn),
          digit(U32.to_nat(U32.mod(nn, 10))), last_digit(uu, nn)),
        digit_value(U32.to_nat(U32.mod(nn, 10)), P1.u_mod(uu, nn)))),
    P1.u_div(uu, nn))

# the value of the digits before some text is read before it, once whether the
# number is 0 is known
law shown_value_at:
  for +uu: Unit
  for +fuel: Nat
  for +nn: U32
  for +rest: String
  for zero: Bool
  for ez: {U32.is_zero(nn) == zero : Bool}
  for ih: {L1.dec_val(String.to_list(U32.show.go(fuel, U32.div(nn, 10), SCon{last(nn), rest})), 0n)
    == L1.dec_val(String.to_list(SCon{last(nn), rest}), U32.to_nat(U32.div(nn, 10))) : Nat}
  {L1.dec_val(String.to_list(U32.show.fin(fuel, rest, nn, zero)), 0n)
    == L1.dec_val(String.to_list(rest), U32.to_nat(nn)) : Nat}

def shown_value_at(uu, fuel, nn, rest, zero, ez, ih):
  match zero:
    case True{}:
      Equal.cong(U32, Nat, xx => L1.dec_val(String.to_list(rest), U32.to_nat(xx)), 0, nn,
        Equal.sym(U32, nn, 0, Words.ueq(nn, 0, ez)))
    case False{}:
      Equal.trans(Nat, L1.dec_val(String.to_list(U32.show.go(fuel, U32.div(nn, 10), SCon{last(nn), rest})), 0n),
        L1.dec_val(String.to_list(SCon{last(nn), rest}), U32.to_nat(U32.div(nn, 10))),
        L1.dec_val(String.to_list(rest), U32.to_nat(nn)), ih,
        Equal.cong(Nat, Nat, xx => L1.dec_val(String.to_list(rest), xx),
          Nat.add(Nat.mul(U32.to_nat(U32.div(nn, 10)), 10n), Nat.sub(U32.to_nat(Char.to_u32(last(nn))), 48n)),
          U32.to_nat(nn), ten_and_last(uu, nn)))

# the digits before some text have the number's value
law shown_value:
  for +uu: Unit
  for fuel: Nat
  for +nn: U32
  for +rest: String
  for hh: {tenths(fuel, nn) == 0 : U32}
  {L1.dec_val(String.to_list(U32.show.go(fuel, nn, rest)), 0n)
    == L1.dec_val(String.to_list(rest), U32.to_nat(nn)) : Nat}

def shown_value(uu, fuel, nn, rest, hh):
  match fuel:
    case 0n:
      Equal.cong(U32, Nat, xx => L1.dec_val(String.to_list(rest), U32.to_nat(xx)), 0, nn, Equal.sym(U32, nn, 0, hh))
    case 1n+(+less):
      shown_value_at(uu, less, nn, rest, U32.is_zero(nn), {==},
        shown_value(uu, less, U32.div(nn, 10), SCon{last(nn), rest}, hh))

# as shown_value_at, for whether they are all digits
law shown_digits_at:
  for +uu: Unit
  for +fuel: Nat
  for +nn: U32
  for +rest: String
  for zero: Bool
  for ih: {D1.digits_end(String.to_list(U32.show.go(fuel, U32.div(nn, 10), SCon{last(nn), rest})))
    == D1.digits_end(String.to_list(SCon{last(nn), rest})) : Bool}
  {D1.digits_end(String.to_list(U32.show.fin(fuel, rest, nn, zero))) == D1.digits_end(String.to_list(rest)) : Bool}

def shown_digits_at(uu, fuel, nn, rest, zero, ih):
  match zero:
    case True{}:
      {==}
    case False{}:
      Equal.trans(Bool, D1.digits_end(String.to_list(U32.show.go(fuel, U32.div(nn, 10), SCon{last(nn), rest}))),
        D1.digits_end(String.to_list(SCon{last(nn), rest})), D1.digits_end(String.to_list(rest)), ih,
        Equal.cong(Bool, Bool, xx => D1.when(xx, D1.digits_end(String.to_list(rest)), False{}), D2.digit(last(nn)),
          True{}, Equal.trans(Bool, D2.digit(last(nn)), D2.digit(digit(U32.to_nat(U32.mod(nn, 10)))), True{},
            Equal.cong(Char, Bool, xx => D2.digit(xx), last(nn), digit(U32.to_nat(U32.mod(nn, 10))),
              last_digit(uu, nn)),
            digit_is(U32.to_nat(U32.mod(nn, 10)), P1.u_mod(uu, nn)))))

# what is written before some text is all digits
law shown_digits:
  for +uu: Unit
  for fuel: Nat
  for +nn: U32
  for +rest: String
  {D1.digits_end(String.to_list(U32.show.go(fuel, nn, rest))) == D1.digits_end(String.to_list(rest)) : Bool}

def shown_digits(uu, fuel, nn, rest):
  match fuel:
    case 0n:
      {==}
    case 1n+(+less):
      shown_digits_at(uu, less, nn, rest, U32.is_zero(nn),
        shown_digits(uu, less, U32.div(nn, 10), SCon{last(nn), rest}))

# 0 writes nothing
law shown_none:
  for fuel: Nat
  for +rest: String
  {U32.show.go(fuel, 0, rest) == rest : String}

def shown_none(fuel, rest):
  match fuel:
    case 0n:
      {==}
    case 1n+_:
      {==}

# the last digit of a number below ten that is not 0 starts a JSON number
law first_last:
  for ones: Nat
  for hh: {Nat.is_lt(ones, 10n) == True{} : Bool}
  for some: {Nat.is_eq(ones, 0n) == False{} : Bool}
  {V.num.ok.step(V.NStart{}, Char.to_u32(digit(ones))) == V.NDig{} : V.Num}

def first_last(ones, hh, some):
  match ones:
    case 0n:
      Empty.absurd({V.num.ok.step(V.NStart{}, 48) == V.NDig{} : V.Num},
        Facts.false_true(Equal.sym(Bool, True{}, False{}, some)))
    case 1n+less:
      Facts.first_digit(False{}, less, hh)

# a U32 that is not 0 has a value that is not 0
law some_value:
  for +nn: U32
  for +some: {U32.is_zero(nn) == False{} : Bool}
  for value: Nat
  for +ev: {U32.to_nat(nn) == value : Nat}
  {Nat.is_eq(value, 0n) == False{} : Bool}

def some_value(nn, some, value, ev):
  match value:
    case 0n:
      Empty.absurd({True{} == False{} : Bool}, Facts.false_true(Equal.trans(Bool, False{}, U32.is_zero(nn), True{},
        Equal.sym(Bool, U32.is_zero(nn), False{}, some),
        Equal.cong(U32, Bool, xx => U32.is_zero(xx), nn, 0, L1.u32_nat_inj(nn, 0, ev)))))
    case 1n+_:
      {==}

# a U32 whose tenth is 0 is its last digit
law only_last:
  for +uu: Unit
  for +nn: U32
  for hq: {U32.div(nn, 10) == 0 : U32}
  {U32.to_nat(nn) == U32.to_nat(U32.mod(nn, 10)) : Nat}

def only_last(uu, nn, hq):
  Equal.trans(Nat, U32.to_nat(nn), whole(nn), U32.to_nat(U32.mod(nn, 10)),
    Equal.sym(Nat, whole(nn), U32.to_nat(nn), P1.u_div(uu, nn)),
    Equal.cong(U32, Nat, xx => Nat.add(Nat.mul(U32.to_nat(xx), 10n), U32.to_nat(U32.mod(nn, 10))), U32.div(nn, 10), 0,
      hq))

# the last digit read, when what is read before it takes a digit
law last_read:
  for +uu: Unit
  for +nn: U32
  for +rest: String
  for +before: V.Num
  for takes: {V.num.ok.step(before, Char.to_u32(digit(U32.to_nat(U32.mod(nn, 10))))) == V.NDig{} : V.Num}
  {V.num.ok.go(SCon{last(nn), rest}, before) == V.num.ok.go(rest, V.NDig{}) : Bool}

def last_read(uu, nn, rest, before, takes):
  Equal.trans(Bool, V.num.ok.go(SCon{last(nn), rest}, before),
    V.num.ok.go(SCon{digit(U32.to_nat(U32.mod(nn, 10))), rest}, before), V.num.ok.go(rest, V.NDig{}),
    Equal.cong(Char, Bool, xx => V.num.ok.go(SCon{xx, rest}, before), last(nn), digit(U32.to_nat(U32.mod(nn, 10))),
      last_digit(uu, nn)),
    Equal.cong(V.Num, Bool, xx => V.num.ok.go(rest, xx),
      V.num.ok.step(before, Char.to_u32(digit(U32.to_nat(U32.mod(nn, 10))))), V.NDig{}, takes))

# where a number's last digit is read, it is among its digits, once whether
# there are digits before it is known
law shown_number_at:
  for +uu: Unit
  for +fuel: Nat
  for +nn: U32
  for +rest: String
  for +some: {U32.is_zero(nn) == False{} : Bool}
  for none: Bool
  for +en: {U32.is_zero(U32.div(nn, 10)) == none : Bool}
  for ih: @+more: {U32.is_zero(U32.div(nn, 10)) == False{} : Bool}
    -> {V.num.ok.go(U32.show.go(fuel, U32.div(nn, 10), SCon{last(nn), rest}), V.NStart{})
      == V.num.ok.go(SCon{last(nn), rest}, V.NDig{}) : Bool}
  {V.num.ok.go(U32.show.go(fuel, U32.div(nn, 10), SCon{last(nn), rest}), V.NStart{})
    == V.num.ok.go(rest, V.NDig{}) : Bool}

def shown_number_at(uu, fuel, nn, rest, some, none, en, ih):
  match none:
    case True{}:
      +hq = Words.ueq(U32.div(nn, 10), 0, en)
      Equal.trans(Bool, V.num.ok.go(U32.show.go(fuel, U32.div(nn, 10), SCon{last(nn), rest}), V.NStart{}),
        V.num.ok.go(SCon{last(nn), rest}, V.NStart{}), V.num.ok.go(rest, V.NDig{}),
        Equal.cong(String, Bool, xx => V.num.ok.go(xx, V.NStart{}),
          U32.show.go(fuel, U32.div(nn, 10), SCon{last(nn), rest}), SCon{last(nn), rest},
          Equal.trans(String, U32.show.go(fuel, U32.div(nn, 10), SCon{last(nn), rest}),
            U32.show.go(fuel, 0, SCon{last(nn), rest}), SCon{last(nn), rest},
            Equal.cong(U32, String, xx => U32.show.go(fuel, xx, SCon{last(nn), rest}), U32.div(nn, 10), 0, hq),
            shown_none(fuel, SCon{last(nn), rest}))),
        last_read(uu, nn, rest, V.NStart{}, first_last(U32.to_nat(U32.mod(nn, 10)), P1.u_mod(uu, nn),
          some_value(nn, some, U32.to_nat(U32.mod(nn, 10)), only_last(uu, nn, hq)))))
    case False{}:
      Equal.trans(Bool, V.num.ok.go(U32.show.go(fuel, U32.div(nn, 10), SCon{last(nn), rest}), V.NStart{}),
        V.num.ok.go(SCon{last(nn), rest}, V.NDig{}), V.num.ok.go(rest, V.NDig{}), ih(en),
        last_read(uu, nn, rest, V.NDig{}, Facts.next_digit(U32.to_nat(U32.mod(nn, 10)), P1.u_mod(uu, nn))))

# after the digits of a number that is not 0, a JSON number is among its digits
law shown_number:
  for +uu: Unit
  for fuel: Nat
  for +nn: U32
  for +rest: String
  for +hh: {tenths(fuel, nn) == 0 : U32}
  for +some: {U32.is_zero(nn) == False{} : Bool}
  {V.num.ok.go(U32.show.go(fuel, nn, rest), V.NStart{}) == V.num.ok.go(rest, V.NDig{}) : Bool}

def shown_number(uu, fuel, nn, rest, hh, some):
  match fuel:
    case 0n:
      Empty.absurd({V.num.ok.go(rest, V.NStart{}) == V.num.ok.go(rest, V.NDig{}) : Bool},
        Facts.false_true(Equal.trans(Bool, False{}, U32.is_zero(nn), True{},
          Equal.sym(Bool, U32.is_zero(nn), False{}, some),
          Equal.cong(U32, Bool, xx => U32.is_zero(xx), nn, 0, hh))))
    case 1n+(+less):
      %Equal.sym(Bool, U32.is_zero(nn), False{}, some) :
        {V.num.ok.go(U32.show.fin(less, rest, nn, _), V.NStart{}) == V.num.ok.go(rest, V.NDig{}) : Bool}
      shown_number_at(uu, less, nn, rest, some, U32.is_zero(U32.div(nn, 10)), {==},
        more => shown_number(uu, less, U32.div(nn, 10), SCon{last(nn), rest}, hh, more))

# --- the text of a U32 ---

# it is a JSON number, once whether it is 0 is known
law text_number:
  for +uu: Unit
  for +nn: U32
  for zero: Bool
  for +ez: {U32.is_zero(nn) == zero : Bool}
  {V.num.ok(U32.show.if(nn, zero)) == True{} : Bool}

def text_number(uu, nn, zero, ez):
  match zero:
    case True{}:
      {==}
    case False{}:
      shown_number(uu, 10n, nn, SNil{}, tenths_end(uu, nn), ez)

# it is all digits
law text_digits:
  for +uu: Unit
  for +nn: U32
  for zero: Bool
  {D1.digits_end(String.to_list(U32.show.if(nn, zero))) == True{} : Bool}

def text_digits(uu, nn, zero):
  match zero:
    case True{}:
      {==}
    case False{}:
      shown_digits(uu, 10n, nn, SNil{})

# and they have its value
law text_value:
  for +uu: Unit
  for +nn: U32
  for zero: Bool
  for ez: {U32.is_zero(nn) == zero : Bool}
  {L1.dec_val(String.to_list(U32.show.if(nn, zero)), 0n) == U32.to_nat(nn) : Nat}

def text_value(uu, nn, zero, ez):
  match zero:
    case True{}:
      Equal.cong(U32, Nat, xx => U32.to_nat(xx), 0, nn, Equal.sym(U32, nn, 0, Words.ueq(nn, 0, ez)))
    case False{}:
      shown_value(uu, 10n, nn, SNil{}, tenths_end(uu, nn))

def Laws.u32_written(nn):
  Facts.num_keeps(U32.show(nn), text_number(Unit{}, nn, U32.is_zero(nn), {==}))

# a U32 read as a Nat that is another's value is that other
law read_is:
  for +nn: U32
  for read: Maybe<&2, U32>
  for hh: {L1.u32_nat(read) == Some{U32.to_nat(nn)} : Maybe<&2, Nat>}
  {read == Some{nn} : Maybe<&2, U32>}

def read_is(nn, read, hh):
  match read:
    case None{}:
      Empty.absurd({None{} == Some{nn} : Maybe<&2, U32>}, Facts.false_true(Equal.cong(Maybe<&2, Nat>, Bool,
        xx => Maybe.is_some(&2, Nat, xx), None{}, Some{U32.to_nat(nn)}, hh)))
    case Some{+got}:
      Equal.cong(U32, Maybe<&2, U32>, xx => Some{xx}, got, nn, L1.u32_nat_inj(got, nn, Equal.cong(Maybe<&2, Nat>, Nat,
        xx => Maybe.default(&2, Nat, xx, 0n), Some{U32.to_nat(got)}, Some{U32.to_nat(nn)}, hh)))

# the value the digits have, read as as_u32 reads it
law text_read:
  for +uu: Unit
  for +nn: U32
  {L1.dec_u32(String.to_list(U32.show(nn))) == Some{U32.to_nat(nn)} : Maybe<&2, Nat>}

def text_read(uu, nn):
  +cs = String.to_list(U32.show(nn))
  +decimal = P1.num_dec(cs, Equal.trans(Bool, D1.number(cs), V.num.ok(U32.show(nn)), True{},
    Equal.sym(Bool, V.num.ok(U32.show(nn)), D1.number(cs), L2.num_grammar(U32.show(nn))),
    text_number(uu, nn, U32.is_zero(nn), {==})), text_digits(uu, nn, U32.is_zero(nn)))
  %Equal.sym(Bool, D1.decimal(cs), True{}, decimal) :
    {L1.nat_if(Bool.and(_, L1.fits(32n, L1.dec_val(cs, 0n))), L1.dec_val(cs, 0n)) == Some{U32.to_nat(nn)}
      : Maybe<&2, Nat>}
  %Equal.sym(Nat, L1.dec_val(cs, 0n), U32.to_nat(nn), text_value(uu, nn, U32.is_zero(nn), {==})) :
    {L1.nat_if(L1.fits(32n, _), _) == Some{U32.to_nat(nn)} : Maybe<&2, Nat>}
  %Equal.sym(Bool, L1.fits(32n, U32.to_nat(nn)), True{}, Equal.trans(Bool, L1.fits(32n, U32.to_nat(nn)),
    Nat.is_lt(U32.to_nat(nn), M3.pow2u(32n, uu)), True{}, P1.fits_lt_u(32n, uu, U32.to_nat(nn)),
    M3.u_bound(uu, nn))) : {L1.nat_if(_, U32.to_nat(nn)) == Some{U32.to_nat(nn)} : Maybe<&2, Nat>}
  {==}

def Laws.u32_read_back(nn):
  read_is(nn, Ezjson.as_u32(Ezjson.num(U32.show(nn))), Equal.trans(Maybe<&2, Nat>,
    L1.u32_nat(Ezjson.as_u32(Ezjson.num(U32.show(nn)))), L1.dec_u32(String.to_list(U32.show(nn))),
    Some{U32.to_nat(nn)}, L1.as_u32_num(U32.show(nn)), text_read(Unit{}, nn)))
