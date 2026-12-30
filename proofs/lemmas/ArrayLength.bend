# len over arrays, and the parser's order on a value's tokens
import Base
import ../../src/value.bend as V
import ../../laws/LenCountsItems.bend as L1
import ../../laws/defs/GrammarDerivations.bend as D1
import ../../main.bend as Ezjson
import ./PlainCells.bend as M1
import ../../src/facts.bend as Facts

# Unit for True, Empty for False: tells them apart
def true_ty(bb: Bool) -> Type:
  match bb:
    case False{}:
      Empty
    case True{}:
      Unit

# True is never False
law true_false:
  for e: {True{} == False{} : Bool}
  Empty

def true_false(e):
  %e : true_ty(_)
  Unit{}

# an array has as many cells as elements built it
law len_arr_go:
  for xs: List<&2, V.Json>
  {M1.cells_len(Facts.arr_cells(xs)) == List.length(&2, V.Json, xs) : Nat}

def len_arr_go(xs):
  match xs:
    case Nil{}:
      {==}
    case hd <> tl:
      %len_arr_go(tl) : {1n+M1.cells_len(Facts.arr_cells(tl)) == 1n+_ : Nat}
      {==}

# the length of an array built from a list
law len_arr_plain:
  for +xs: List<&2, V.Json>
  {Ezjson.len(Ezjson.arr(xs)) == U32.from_nat(List.length(&2, V.Json, xs)) : U32}

def len_arr_plain(xs):
  ea = Equal.sym(V.Json, V.arr(xs), V.JArr{Facts.arr_cells(xs)}, M1.arr_plain(xs))
  %ea : {Ezjson.len(_) == U32.from_nat(List.length(&2, V.Json, xs)) : U32}
  Equal.cong(Nat, U32, zz => U32.from_nat(zz), V.len.go(Facts.arr_cells(xs), 0n), List.length(&2, V.Json, xs),
    Equal.trans(Nat, V.len.go(Facts.arr_cells(xs), 0n), M1.cells_len(Facts.arr_cells(xs)), List.length(&2, V.Json, xs),
      M1.len_plain(Facts.arr_cells(xs)), len_arr_go(xs)))

def L1.len_arr(xs):
  len_arr_plain(xs)

# WP-P1: the parser on a value's tokens

# WP-H: parse on spans against parse on what they cover

# a span comparison that has missed stays missed
law span_miss:
  for +src: String
  for +zero: Bool
  for +key: String
  for +nn: U32
  {V.span.eq.go(src, False{}, zero, key, nn) == False{} : Bool}

def span_miss(src, _zero, _key, _nn):
  match src:
    case SNil{}:
      {==}
    case SCon{_a, _as}:
      {==}

# span_eq_go, one character on, with its comparison named
law span_eq_at:
  for b: Bool
  for +as: String
  for +bs: String
  for +nn: U32
  for ih: {V.span.eq.go(as, True{}, U32.is_zero(U32.sub(nn, 1)), bs, U32.sub(nn, 1)) ==
    String.eq(V.span.str(as, U32.sub(nn, 1), U32.is_zero(U32.sub(nn, 1))), bs) : Bool}
  {V.span.eq.go(as, b, U32.is_zero(U32.sub(nn, 1)), bs, U32.sub(nn, 1)) ==
    String.eq.go(V.span.str(as, U32.sub(nn, 1), U32.is_zero(U32.sub(nn, 1))), bs, b) : Bool}

def span_eq_at(b, as, bs, nn, ih):
  match b:
    case False{}:
      span_miss(as, U32.is_zero(U32.sub(nn, 1)), bs, U32.sub(nn, 1))
    case True{}:
      ih

# comparing a span with a key is comparing what the span covers with it
law span_eq_go:
  for +src: String
  for +zero: Bool
  for +key: String
  for +nn: U32
  {V.span.eq.go(src, True{}, zero, key, nn) == String.eq(V.span.str(src, nn, zero), key) : Bool}

def span_eq_go(src, zero, key, nn):
  match src:
    case SNil{}:
      match zero:
        case True{}:
          match key:
            case SNil{}:
              {==}
            case SCon{_b, _bs}:
              {==}
        case False{}:
          match key:
            case SNil{}:
              {==}
            case SCon{_b, _bs}:
              {==}
    case SCon{Chr{+xx}, +as}:
      match zero:
        case True{}:
          match key:
            case SNil{}:
              {==}
            case SCon{_b, _bs}:
              {==}
        case False{}:
          match key:
            case SNil{}:
              {==}
            case SCon{Chr{+yy}, +bs}:
              span_eq_at(Cmp.is_eq(U32.cmp(xx, yy)), as, bs, nn,
                span_eq_go(as, U32.is_zero(U32.sub(nn, 1)), bs, U32.sub(nn, 1)))

# pieces spelled in front of a tail
def sp(ps: List<&2, D1.Piece>, tail: String) -> String:
  match ps:
    case Nil{}:
      tail
    case pc <> tl:
      D1.piece.text(pc) ++ sp(tl, tail)
