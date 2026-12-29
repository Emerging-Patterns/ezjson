# For every value `j` and function `one`, `as_list(~A, ~one, j)` is `Some` of
# what `one` reads from each element of `j`, in order, when `j` is an array and
# `one` reads every element; it is none when `j` is not an array, or when `one`
# reads any element as none. So a list written by `arr_of` is read back whole
# by whatever reads back what its `one` writes
import Base
import ../src/value.bend as V
import ../main.bend as Ezjson
import ./defs/ArrayAccess.bend as D1

# an element read, and the ones after it: none when either did not read
def both(-A: Data, got: Maybe<&2, A>, rest: Maybe<&2, List<&2, A>>) -> Maybe<&2, List<&2, A>>:
  match got rest:
    case Some{xx} Some{xs}:
      Some{xx <> xs}
    case _ _:
      None{}

# each value as `one` reads it, in order; none when one of them does not read
def every(~A: Data, ~one: V.Json -> Maybe<&2, A>, vals: List<&2, V.Json>) -> Maybe<&2, List<&2, A>>:
  match vals:
    case Nil{}:
      Some{[]}
    case hd <> tl:
      both(A, one(hd), every(~A, ~one, tl))

# LAW: as_list of an array is every item of it as `one` reads it, or none
law as_list_arr:
  for ~A: Data
  for ~one: V.Json -> Maybe<&2, A>
  for +val: V.Json
  for h_arr: {D1.is_arr(val) == True{} : Bool}
  {Ezjson.as_list(~A, ~one, val) == every(~A, ~one, Ezjson.items(val)) : Maybe<&2, List<&2, A>>}

# LAW: as_list of a value that is not an array is none
law as_list_not_arr:
  for ~A: Data
  for ~one: V.Json -> Maybe<&2, A>
  for +val: V.Json
  for h_kind: {D1.is_arr(val) == False{} : Bool}
  {Ezjson.as_list(~A, ~one, val) == None{} : Maybe<&2, List<&2, A>>}

# LAW: as_list reads back the list arr_of wrote, when its reader reads back
# each element
law as_list_arr_of:
  for ~A: Data
  for ~put: A -> V.Json
  for ~one: V.Json -> Maybe<&2, A>
  for ~h_back: @elem: A -> {one(put(elem)) == Some{elem} : Maybe<&2, A>}
  for +xs: List<&2, A>
  {Ezjson.as_list(~A, ~one, Ezjson.arr_of(~A, ~put, xs)) == Some{xs} : Maybe<&2, List<&2, A>>}
