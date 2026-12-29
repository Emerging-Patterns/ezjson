# src/js: a JSON number's text written the way JavaScript writes a number
# (ECMA-262 Number::toString, which JSON.stringify, RFC 8785 and Go's
# encoding/json use for a double). The text is split as src/fixed splits it;
# the zeros around its digits are dropped; where the point then stands picks
# plain digits or an exponent. The digits are the text's own, never those of
# a binary float.
import Base
import ./value.bend as V
import ./fixed.bend as F

# a number's significant digits and where its point stands: the value is
# 0.<digits> times ten to `up` less `down`
type Sig is Data:
  Sig{digits: String, up: Nat, down: Nat}

# --- the significant digits ---

# digits and how many 0s were dropped from their start
type Led is Data:
  Led{zeros: Nat, rest: String}

# one more 0 dropped
def led.one(led: Led) -> Led:
  match led:
    case Led{zeros, rest}:
      Led{1n+zeros, rest}

# a leading 0 is dropped and counted; any other digit ends the count
def lead.at(zero: Bool, ch: Char, tl: String, more: Unit -> Led) -> Led:
  match zero:
    case True{}:
      led.one(more(Unit{}))
    case False{}:
      Led{0n, SCon{ch, tl}}

# digits with their leading 0s dropped and counted
def lead(txt: String) -> Led:
  match txt:
    case SNil{}:
      Led{0n, ""}
    case SCon{+hd, +tl}:
      lead.at(Char.is_eq(hd, '0'), hd, tl, _u => lead(tl))

# a digit before digits already trimmed: a 0 with none after it is dropped
def trail.at(zero: Bool, ch: Char, rest: String) -> String:
  match zero rest:
    case True{} SNil{}:
      ""
    case True{} SCon{hd, tl}:
      SCon{ch, SCon{hd, tl}}
    case False{} rst:
      SCon{ch, rst}

# digits with their trailing 0s dropped
def trail(txt: String) -> String:
  match txt:
    case SNil{}:
      ""
    case SCon{+hd, tl}:
      trail.at(Char.is_eq(hd, '0'), hd, trail(tl))

# the significant digits, given the 0s dropped from their start, the count of
# integer digits and the exponent
def sig.of(led: Led, whole: Nat, neg: Bool, exp: Nat) -> Sig:
  match led neg:
    case Led{zeros, rest} False{}:
      Sig{trail(rest), Nat.add(whole, exp), zeros}
    case Led{zeros, rest} True{}:
      Sig{trail(rest), whole, Nat.add(zeros, exp)}

# the significant digits of integer and fraction digits and an exponent
def sig(+int: String, frac: String, neg: Bool, exp: Nat) -> Sig:
  sig.of(lead(int ++ frac), String.length(int), neg, exp)

# --- writing ---

# the digits after the first, behind a point; nothing when there is none
def tail(rest: String) -> String:
  match rest:
    case SNil{}:
      ""
    case SCon{hd, tl}:
      "." ++ SCon{hd, tl}

# one digit, the point, the other digits
def mant(digits: String) -> String:
  match digits:
    case SNil{}:
      ""
    case SCon{hd, tl}:
      SCon{hd, tail(tl)}

# a value of 1 or more with all its digits before the point, or some after it
def whole.at(all: Bool, +digits: String, +nn: Nat) -> String:
  match all:
    case True{}:
      digits ++ String.repeat("0", Nat.sub(nn, String.length(digits)))
    case False{}:
      String.take(digits, nn) ++ "." ++ String.drop(digits, nn)

# a value of 1 or more: plain up to 21 digits before the point
def whole(plain: Bool, +digits: String, +nn: Nat) -> String:
  match plain:
    case True{}:
      whole.at(Nat.is_le(String.length(digits), nn), digits, nn)
    case False{}:
      mant(digits) ++ "e+" ++ Nat.show(Nat.sub(nn, 1n))

# a value below 1: plain up to 5 0s after the point
def small(plain: Bool, digits: String, +mm: Nat) -> String:
  match plain:
    case True{}:
      "0." ++ String.repeat("0", mm) ++ digits
    case False{}:
      mant(digits) ++ "e-" ++ Nat.show(1n+mm)

# digits with the point `nn` places into them, or `mm` places before them
# when `nn` is 0
def layout(+nn: Nat, digits: String, +mm: Nat) -> String:
  match nn:
    case 0n:
      small(Nat.is_le(mm, 5n), digits, mm)
    case 1n+kk:
      whole(Nat.is_le(1n+kk, 21n), digits, 1n+kk)

# a number's text from its significant digits and sign; no digit is a zero,
# written with no sign
def write(sg: Sig, neg: Bool) -> String:
  match sg neg:
    case Sig{SNil{}, _up, _down} _:
      "0"
    case Sig{SCon{hd, tl}, +up, +down} False{}:
      layout(Nat.sub(up, down), SCon{hd, tl}, Nat.sub(down, up))
    case Sig{SCon{hd, tl}, +up, +down} True{}:
      "-" ++ layout(Nat.sub(up, down), SCon{hd, tl}, Nat.sub(down, up))

# --- the number ---

# an exponent's digits as a number: none is 0, and one past a U32 is None
def exponent(digits: String) -> Maybe<&2, U32>:
  match digits:
    case SNil{}:
      Some{0}
    case SCon{hd, tl}:
      U32.read(SCon{hd, tl})

# the text of a number split into its parts, or None without an exponent
def placed(
  exp: Maybe<&2, U32>,
  minus: Bool,
  +int: String,
  frac: String,
  neg: Bool
) -> Maybe<&2, String>:
  match exp:
    case None{}:
      None{}
    case Some{kk}:
      Some{write(sig(int, frac, neg, U32.to_nat(kk)), minus)}

# the text of a number split into its parts
def parted(
  pts: (String & String) & (Bool & String),
  minus: Bool
) -> Maybe<&2, String>:
  ((int, frac), (neg, exp)) = pts
  placed(exponent(exp), minus, int, frac, neg)

# a sign, then the unsigned rest
def text.at(minus: Bool, ch: Char, tl: String) -> Maybe<&2, String>:
  match minus:
    case True{}:
      parted(F.parts(tl), True{})
    case False{}:
      parted(F.parts(SCon{ch, tl}), False{})

# a number's text
def text(txt: String) -> Maybe<&2, String>:
  match txt:
    case SNil{}:
      parted(F.parts(""), False{})
    case SCon{+hd, tl}:
      text.at(Char.is_eq(hd, '-'), hd, tl)

# the text when `ok`, else None
def js.go(ok: Bool, raw: String) -> Maybe<&2, String>:
  match ok:
    case True{}:
      text(raw)
    case False{}:
      None{}

# a JSON number's text as JavaScript writes it, or None when it is not one
def js(+raw: String) -> Maybe<&2, String>:
  js.go(V.num.ok(raw), raw)
