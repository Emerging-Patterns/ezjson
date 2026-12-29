# proofs of laws/LenCountsItems.bend
import Base
import ../src/value.bend as V
import ../main.bend as Ezjson
import ../laws/LenCountsItems.bend as Laws
import ./lemmas/ArrayLength.bend as M1
import ./lemmas/PlainCells.bend as M2

# the pairs' cells turned around are the plain ones, and len.go counts one a
# pair on top of `nn`
def len_obj_goal(ps: List<&1, String & V.Json>, acc: V.Json, nn: Nat) -> Type:
  ({V.reverse(V.obj.go(ps, acc), V.JNil{}) == V.reverse(acc, M2.obj_cells(ps)) : V.Json}
    & {V.len.go(M2.obj_cells(ps), nn) == Nat.add(nn, List.length(&1, String & V.Json, ps)) : Nat})

# one pair more
law len_obj_cons:
  for -kk: String
  for -vv: V.Json
  for -tl: List<&1, String & V.Json>
  for -acc: V.Json
  for +nn: Nat
  for ih: len_obj_goal(tl, V.JPair{kk, vv, acc}, 1n+nn)
  len_obj_goal((kk, vv) <> tl, acc, nn)

def len_obj_cons(kk, vv, tl, acc, nn, ih):
  (et, el) = ih
  (et, Equal.trans(Nat, V.len.go(M2.obj_cells(tl), 1n+nn), 1n+Nat.add(nn, List.length(&1, String & V.Json, tl)),
    Nat.add(nn, 1n+List.length(&1, String & V.Json, tl)), el, Equal.sym(Nat, Nat.add(nn, 1n+List.length(&1,
      String & V.Json, tl)), 1n+Nat.add(nn, List.length(&1, String & V.Json, tl)), M2.add_one(nn, List.length(&1,
        String & V.Json, tl)))))

# the cells obj builds from pairs, and how many they are
law len_obj_go:
  for ps: List<&1, String & V.Json>
  for -acc: V.Json
  for +nn: Nat
  len_obj_goal(ps, acc, nn)

def len_obj_go(ps, acc, nn):
  match ps:
    case Nil{}:
      ({==}, Equal.sym(Nat, Nat.add(nn, 0n), nn, M2.add_zero(nn)))
    case (kk, vv) <> tl:
      len_obj_cons(kk, vv, tl, acc, nn, len_obj_go(tl, V.JPair{kk, vv, acc}, 1n+nn))

# the length of an object whose cells are known to be the plain ones
law len_obj_top:
  for -cells: V.Json
  for -plain: V.Json
  for -size: Nat
  for got: ({cells == plain : V.Json} & {V.len.go(plain, 0n) == size : Nat})
  {U32.from_nat(V.len.go(cells, 0n)) == U32.from_nat(size) : U32}

def len_obj_top(cells, plain, size, got):
  (et, el) = got
  Equal.cong(Nat, U32, zz => U32.from_nat(zz), V.len.go(cells, 0n), size,
    Equal.trans(Nat, V.len.go(cells, 0n), V.len.go(plain, 0n), size, Equal.cong(V.Json, Nat, zz => V.len.go(zz, 0n),
      cells, plain, et), el))

def Laws.len_obj(ps):
  len_obj_top(V.reverse(V.obj.go(ps, V.JNil{}), V.JNil{}), M2.obj_cells(ps), List.length(&1, String & V.Json, ps),
    len_obj_go(ps, V.JNil{}, 0n))

def Laws.len_scalar(val, h_arr, h_obj):
  match val:
    case V.JNull{}:
      {==}
    case V.JBool{_}:
      {==}
    case V.JNum{_}:
      {==}
    case V.JStr{_}:
      {==}
    case V.JArr{its}:
      Empty.absurd({Ezjson.len(V.JArr{its}) == 0 : U32},
        M1.true_false(h_arr))
    case V.JObj{ps}:
      Empty.absurd({Ezjson.len(V.JObj{ps}) == 0 : U32},
        M1.true_false(h_obj))
    case V.JNil{}:
      {==}
    case V.JCons{_, _}:
      {==}
    case V.JPair{_, _, _}:
      {==}
    case V.JSpan{_, _}:
      {==}
    case V.JBind{_, _, _, _}:
      {==}
