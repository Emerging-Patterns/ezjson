# Digits with the point `n` places into them are written as ECMA-262's
# Number::toString writes them (steps 6 to 10 of its radix 10 form): with `n`
# from 1 to 21, all the digits and then `0`s up to the point when they end
# before it, else the first `n` digits, `.` and the rest; with the point `m`
# places before the digits, `m` from 0 to 5, `0.`, `m` `0`s and the digits;
# otherwise the first digit, a `.` and the others when there are others, `e`,
# the sign, and the exponent's digits. So 1e20 is `100000000000000000000`,
# 1e21 is `1e+21`, 0.000001 is `0.000001` and 0.0000001 is `1e-7`
import Base
import ../src/js.bend as J

# --- numbers as JavaScript writes them ---

# LAW: up to 21 digits before the point, with no digit after it: the digits,
# then 0s up to the point
law place_whole:
  for +kk: Nat
  for +digits: String
  for +mm: Nat
  for +h_n: {Nat.is_le(1n+kk, 21n) == True{} : Bool}
  for +h_k: {Nat.is_le(String.length(digits), 1n+kk) == True{} : Bool}
  {J.layout(1n+kk, digits, mm)
    == digits ++ String.repeat("0", Nat.sub(1n+kk, String.length(digits)))
    : String}

# LAW: up to 21 digits before the point, with digits after it
law place_split:
  for +kk: Nat
  for +digits: String
  for +mm: Nat
  for +h_n: {Nat.is_le(1n+kk, 21n) == True{} : Bool}
  for +h_k: {Nat.is_le(String.length(digits), 1n+kk) == False{} : Bool}
  {J.layout(1n+kk, digits, mm)
    == String.take(digits, 1n+kk) ++ "." ++ String.drop(digits, 1n+kk)
    : String}

# LAW: more than 21 digits before the point: a positive exponent, one less
# than the point's place
law place_up:
  for +kk: Nat
  for +digits: String
  for +mm: Nat
  for +h_n: {Nat.is_le(1n+kk, 21n) == False{} : Bool}
  {J.layout(1n+kk, digits, mm) == J.mant(digits) ++ "e+" ++ Nat.show(kk)
    : String}

# LAW: at most five 0s between the point and the digits: all written out
law place_small:
  for +digits: String
  for +mm: Nat
  for +h_m: {Nat.is_le(mm, 5n) == True{} : Bool}
  {J.layout(0n, digits, mm) == "0." ++ String.repeat("0", mm) ++ digits
    : String}

# LAW: more than five: a negative exponent, one more than those 0s
law place_down:
  for +digits: String
  for +mm: Nat
  for +h_m: {Nat.is_le(mm, 5n) == False{} : Bool}
  {J.layout(0n, digits, mm) == J.mant(digits) ++ "e-" ++ Nat.show(1n+mm)
    : String}

# LAW: before an exponent, a single digit has no point
law mant_one:
  for +ch: Char
  {J.mant(SCon{ch, ""}) == SCon{ch, ""} : String}

# LAW: before an exponent, the first of several digits has a point after it
law mant_more:
  for +ch: Char
  for +c2: Char
  for +tl: String
  {J.mant(SCon{ch, SCon{c2, tl}}) == SCon{ch, "." ++ SCon{c2, tl}} : String}
