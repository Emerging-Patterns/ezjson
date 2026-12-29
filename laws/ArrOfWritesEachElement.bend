# For every list `xs` and function `one`, `arr_of(~A, ~one, xs)` is the array
# of `one(x)` for each `x` of `xs`, in order: what `arr` builds from that list
import Base
import ../src/value.bend as V
import ../main.bend as Ezjson

# each element as `one` writes it, in order
def written(~A: Data, ~one: A -> V.Json, xs: List<&2, A>) -> List<&2, V.Json>:
  match xs:
    case Nil{}:
      []
    case hd <> tl:
      one(hd) <> written(~A, ~one, tl)

# LAW: arr_of is arr of the elements as `one` writes them
law arr_of_arr:
  for ~A: Data
  for ~one: A -> V.Json
  for xs: List<&2, A>
  {Ezjson.arr_of(~A, ~one, xs) == Ezjson.arr(written(~A, ~one, xs)) : V.Json}
