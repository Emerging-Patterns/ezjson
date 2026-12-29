# proofs of laws/JsPlacesPointAsEcmaScript.bend
import Base
import ../src/js.bend as J
import ../laws/JsPlacesPointAsEcmaScript.bend as Laws
import ./lemmas/NatArithmetic.bend as N

def Laws.place_whole(kk, digits, mm, h_n, h_k):
  %Equal.sym(Bool, Nat.is_le(1n+kk, 21n), True{}, h_n)
    : {J.whole(_, digits, 1n+kk)
      == digits ++ String.repeat("0", Nat.sub(1n+kk, String.length(digits)))
      : String}
  %Equal.sym(Bool, Nat.is_le(String.length(digits), 1n+kk), True{}, h_k)
    : {J.whole.at(_, digits, 1n+kk)
      == digits ++ String.repeat("0", Nat.sub(1n+kk, String.length(digits)))
      : String}
  {==}

def Laws.place_split(kk, digits, mm, h_n, h_k):
  %Equal.sym(Bool, Nat.is_le(1n+kk, 21n), True{}, h_n)
    : {J.whole(_, digits, 1n+kk)
      == String.take(digits, 1n+kk) ++ "." ++ String.drop(digits, 1n+kk)
      : String}
  %Equal.sym(Bool, Nat.is_le(String.length(digits), 1n+kk), False{}, h_k)
    : {J.whole.at(_, digits, 1n+kk)
      == String.take(digits, 1n+kk) ++ "." ++ String.drop(digits, 1n+kk)
      : String}
  {==}

def Laws.place_up(kk, digits, mm, h_n):
  %Equal.sym(Bool, Nat.is_le(1n+kk, 21n), False{}, h_n)
    : {J.whole(_, digits, 1n+kk) == J.mant(digits) ++ "e+" ++ Nat.show(kk)
      : String}
  Equal.cong(Nat, String, xx => J.mant(digits) ++ "e+" ++ Nat.show(xx),
    Nat.sub(kk, 0n), kk, N.nat_sub_zero(kk))

def Laws.place_small(digits, mm, h_m):
  %Equal.sym(Bool, Nat.is_le(mm, 5n), True{}, h_m)
    : {J.small(_, digits, mm) == "0." ++ String.repeat("0", mm) ++ digits
      : String}
  {==}

def Laws.place_down(digits, mm, h_m):
  %Equal.sym(Bool, Nat.is_le(mm, 5n), False{}, h_m)
    : {J.small(_, digits, mm) == J.mant(digits) ++ "e-" ++ Nat.show(1n+mm)
      : String}
  {==}

def Laws.mant_one(_ch):
  {==}

def Laws.mant_more(_ch, _c2, _tl):
  {==}
