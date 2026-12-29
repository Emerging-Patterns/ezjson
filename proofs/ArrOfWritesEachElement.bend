# proofs of laws/ArrOfWritesEachElement.bend
import Base
import ../src/value.bend as V
import ../laws/ArrOfWritesEachElement.bend as Laws

# the cells written one by one are those of the elements written
def cells_same(
  ~A: Data,
  ~one: A -> V.Json,
  xs: List<&2, A>,
  acc: V.Json
) -> {V.arr_of.go(~A, ~one, xs, acc) == V.arr.go(Laws.written(~A, ~one, xs), acc) : V.Json}:
  match xs:
    case Nil{}:
      {==}
    case hd <> tl:
      cells_same(~A, ~one, tl, V.JCons{one(hd), acc})

def Laws.arr_of_arr(A, one, xs):
  Equal.cong(V.Json, V.Json, zz => V.JArr{V.reverse(zz, V.JNil{})}, V.arr_of.go(~A, ~one, xs, V.JNil{}),
    V.arr.go(Laws.written(~A, ~one, xs), V.JNil{}), cells_same(~A, ~one, xs, V.JNil{}))
