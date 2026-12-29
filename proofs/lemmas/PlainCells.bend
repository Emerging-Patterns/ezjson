# an array's and an object's cells built, read and counted by plain recursion,
# which is what the proofs read; and that src/value.bend's loops, which carry
# what they have so far, give the same
import Base
import ../../src/value.bend as V

# a list's elements as array cells
def arr_cells(items: List<&2, V.Json>) -> V.Json:
  match items:
    case Nil{}:
      V.JNil{}
    case hd <> tl:
      V.JCons{hd, arr_cells(tl)}

# a list's pairs as object cells
def obj_cells(pairs: List<&1, String & V.Json>) -> V.Json:
  match pairs:
    case Nil{}:
      V.JNil{}
    case (kk, vv) <> tl:
      V.JPair{kk, vv, obj_cells(tl)}

# the elements of a chain of array cells, in order
def cells_items(cells: V.Json) -> List<&2, V.Json>:
  match cells:
    case V.JCons{hd, tl}:
      hd <> cells_items(tl)
    case _:
      []

# how many cells a chain of array or object cells holds
def cells_len(cells: V.Json) -> Nat:
  match cells:
    case V.JCons{_, tl}:
      1n+cells_len(tl)
    case V.JPair{_, _, rr}:
      1n+cells_len(rr)
    case V.JBind{_, _, _, rr}:
      1n+cells_len(rr)
    case _:
      0n

# arr.go's cells turned around follow the ones it was given
law arr_turned:
  for xs: List<&2, V.Json>
  for acc: V.Json
  {V.reverse(V.arr.go(xs, acc), V.JNil{}) == V.reverse(acc, arr_cells(xs)) : V.Json}

def arr_turned(xs, acc):
  match xs:
    case Nil{}:
      {==}
    case hd <> tl:
      arr_turned(tl, V.JCons{hd, acc})

# arr builds the plain cells
law arr_plain:
  for xs: List<&2, V.Json>
  {V.arr(xs) == V.JArr{arr_cells(xs)} : V.Json}

def arr_plain(xs):
  Equal.cong(V.Json, V.Json, zz => V.JArr{zz}, V.reverse(V.arr.go(xs, V.JNil{}), V.JNil{}), arr_cells(xs),
    arr_turned(xs, V.JNil{}))

# obj.go's cells turned around follow the ones it was given
law obj_turned:
  for ps: List<&1, String & V.Json>
  for -acc: V.Json
  {V.reverse(V.obj.go(ps, acc), V.JNil{}) == V.reverse(acc, obj_cells(ps)) : V.Json}

def obj_turned(ps, acc):
  match ps:
    case Nil{}:
      {==}
    case (kk, vv) <> tl:
      obj_turned(tl, V.JPair{kk, vv, acc})

# obj builds the plain cells
law obj_plain:
  for ps: List<&1, String & V.Json>
  {V.obj(ps) == V.JObj{obj_cells(ps)} : V.Json}

def obj_plain(ps):
  Equal.cong(V.Json, V.Json, zz => V.JObj{zz}, V.reverse(V.obj.go(ps, V.JNil{}), V.JNil{}), obj_cells(ps),
    obj_turned(ps, V.JNil{}))

# the same for two objects that end in the same pairs
def obj_two_goal(ps: List<&1, String & V.Json>, ac: V.Json, bc: V.Json) -> Type:
  ({V.reverse(V.obj.go(ps, ac), V.JNil{}) == V.reverse(ac, obj_cells(ps)) : V.Json}
    & {V.reverse(V.obj.go(ps, bc), V.JNil{}) == V.reverse(bc, obj_cells(ps)) : V.Json})

# the cells of two objects that end in the same pairs
law obj_two:
  for ps: List<&1, String & V.Json>
  for -ac: V.Json
  for -bc: V.Json
  obj_two_goal(ps, ac, bc)

def obj_two(ps, ac, bc):
  match ps:
    case Nil{}:
      ({==}, {==})
    case (kk, vv) <> tl:
      obj_two(tl, V.JPair{kk, vv, ac}, V.JPair{kk, vv, bc})

# obj_two, and what a key search says on the pairs' cells: with a hit before
# them, the hit; with a miss, what a search of the cells themselves says
def obj_ends_goal(ps: List<&1, String & V.Json>, ac: V.Json, bc: V.Json, key: String, vv: V.Json) -> Type:
  (obj_two_goal(ps, ac, bc)
    & ({V.find.at(obj_cells(ps), key, True{}, vv) == vv : V.Json}
      & {V.find.at(obj_cells(ps), key, False{}, vv) == V.find(obj_cells(ps), key) : V.Json}))

# the facts of obj_ends_goal, for every list of pairs
law obj_ends:
  for ps: List<&1, String & V.Json>
  for -ac: V.Json
  for -bc: V.Json
  for -key: String
  for -vv: V.Json
  obj_ends_goal(ps, ac, bc, key, vv)

def obj_ends(ps, ac, bc, key, vv):
  match ps:
    case Nil{}:
      (({==}, {==}), ({==}, {==}))
    case (k2, v2) <> tl:
      (obj_two(tl, V.JPair{k2, v2, ac}, V.JPair{k2, v2, bc}), ({==}, {==}))

# `one`, the cells of an object that starts with a pair, and `two`, those of the
# pairs after it, as obj_ends has them
def ends(k2: String, vv: V.Json, one: V.Json, two: V.Json, ps: List<&1, String & V.Json>, key: String) -> Type:
  (({one == V.JPair{k2, vv, obj_cells(ps)} : V.Json} & {two == obj_cells(ps) : V.Json})
    & ({V.find.at(obj_cells(ps), key, True{}, vv) == vv : V.Json}
      & {V.find.at(obj_cells(ps), key, False{}, vv) == V.find(obj_cells(ps), key) : V.Json}))

# items.go's elements turned around follow the ones it was given
law items_turned:
  for cells: V.Json
  for acc: List<&2, V.Json>
  {List.reverse.go(&2, V.Json, V.items.go(cells, acc), []) == List.reverse.go(&2, V.Json, acc, cells_items(cells)) :
    List<&2, V.Json>}

def items_turned(cells, acc):
  match cells:
    case V.JNull{}:
      {==}
    case V.JBool{b0}:
      {==}
    case V.JNum{r0}:
      {==}
    case V.JStr{s0}:
      {==}
    case V.JArr{c0}:
      {==}
    case V.JObj{p0}:
      {==}
    case V.JNil{}:
      {==}
    case V.JCons{hd, tl}:
      items_turned(tl, hd <> acc)
    case V.JPair{k0, v0, r0}:
      {==}
    case V.JSpan{s0, n0}:
      {==}
    case V.JBind{s0, n0, v0, r0}:
      {==}

# items reads the plain elements
law items_plain:
  for cells: V.Json
  {V.items(V.JArr{cells}) == cells_items(cells) : List<&2, V.Json>}

def items_plain(cells):
  items_turned(cells, [])

# one more on the right of a sum
law add_one:
  for aa: Nat
  for -bb: Nat
  {Nat.add(aa, 1n+bb) == 1n+Nat.add(aa, bb) : Nat}

def add_one(aa, bb):
  match aa:
    case 0n:
      {==}
    case 1n+pp:
      Equal.cong(Nat, Nat, zz => 1n+zz, Nat.add(pp, 1n+bb), 1n+Nat.add(pp, bb), add_one(pp, bb))

# nothing on the right of a sum
law add_zero:
  for aa: Nat
  {Nat.add(aa, 0n) == aa : Nat}

def add_zero(aa):
  match aa:
    case 0n:
      {==}
    case 1n+pp:
      Equal.cong(Nat, Nat, zz => 1n+zz, Nat.add(pp, 0n), pp, add_zero(pp))

# len.go counts the cells on top of what it was given
law len_onto:
  for +cells: V.Json
  for +acc: Nat
  {V.len.go(cells, acc) == Nat.add(cells_len(cells), acc) : Nat}

def len_onto(cells, acc):
  match cells:
    case V.JNull{}:
      {==}
    case V.JBool{b0}:
      {==}
    case V.JNum{r0}:
      {==}
    case V.JStr{s0}:
      {==}
    case V.JArr{c0}:
      {==}
    case V.JObj{p0}:
      {==}
    case V.JNil{}:
      {==}
    case V.JCons{h0, +tl}:
      Equal.trans(Nat, V.len.go(tl, 1n+acc), Nat.add(cells_len(tl), 1n+acc), 1n+Nat.add(cells_len(tl), acc),
        len_onto(tl, 1n+acc), add_one(cells_len(tl), acc))
    case V.JPair{k0, v0, +rr}:
      Equal.trans(Nat, V.len.go(rr, 1n+acc), Nat.add(cells_len(rr), 1n+acc), 1n+Nat.add(cells_len(rr), acc),
        len_onto(rr, 1n+acc), add_one(cells_len(rr), acc))
    case V.JSpan{s0, n0}:
      {==}
    case V.JBind{s0, n0, v0, +rr}:
      Equal.trans(Nat, V.len.go(rr, 1n+acc), Nat.add(cells_len(rr), 1n+acc), 1n+Nat.add(cells_len(rr), acc),
        len_onto(rr, 1n+acc), add_one(cells_len(rr), acc))

# len.go from nothing is the plain count
law len_plain:
  for +cells: V.Json
  {V.len.go(cells, 0n) == cells_len(cells) : Nat}

def len_plain(cells):
  Equal.trans(Nat, V.len.go(cells, 0n), Nat.add(cells_len(cells), 0n), cells_len(cells), len_onto(cells, 0n),
    add_zero(cells_len(cells)))
