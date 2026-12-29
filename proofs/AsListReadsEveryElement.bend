# proofs of laws/AsListReadsEveryElement.bend
import Base
import ../src/value.bend as V
import ../main.bend as Ezjson
import ../laws/ArrOfWritesEachElement.bend as L1
import ../laws/AsListReadsEveryElement.bend as Laws
import ./ItemsGivesElements.bend as P2
import ./lemmas/ArrayLength.bend as M1
import ./lemmas/LexemeOrder.bend as M2
import ./lemmas/PlainCells.bend as M3

# the elements read so far, last first, and then the rest; none when either
# did not read
def onto(-A: Data, acc: Maybe<&2, List<&2, A>>, rest: Maybe<&2, List<&2, A>>) -> Maybe<&2, List<&2, A>>:
  match acc rest:
    case Some{xs} Some{ys}:
      Some{List.reverse.go(&2, A, xs, ys)}
    case _ _:
      None{}

# an element put on the ones before it is the first of the ones after them
law onto_add:
  for -A: Data
  for got: Maybe<&2, A>
  for acc: Maybe<&2, List<&2, A>>
  for rest: Maybe<&2, List<&2, A>>
  {onto(A, V.as_list.add(A, got, acc), rest) == onto(A, acc, Laws.both(A, got, rest)) : Maybe<&2, List<&2, A>>}

def onto_add(A, got, acc, rest):
  match got acc rest:
    case None{} None{} None{}:
      {==}
    case None{} None{} Some{ys}:
      {==}
    case None{} Some{xs} None{}:
      {==}
    case None{} Some{xs} Some{ys}:
      {==}
    case Some{xx} None{} None{}:
      {==}
    case Some{xx} None{} Some{ys}:
      {==}
    case Some{xx} Some{xs} None{}:
      {==}
    case Some{xx} Some{xs} Some{ys}:
      {==}

# turning around what was read is putting nothing after it
law turn_onto:
  for -A: Data
  for acc: Maybe<&2, List<&2, A>>
  {V.as_list.turn(A, acc) == onto(A, acc, Some{[]}) : Maybe<&2, List<&2, A>>}

def turn_onto(A, acc):
  match acc:
    case None{}:
      {==}
    case Some{xs}:
      {==}

# as_list.go reads every item of the cells, after the ones it was given
def go_every(
  ~A: Data,
  ~one: V.Json -> Maybe<&2, A>,
  +cells: V.Json,
  +acc: Maybe<&2, List<&2, A>>
) -> {V.as_list.turn(A, V.as_list.go(~A, ~one, cells, acc))
    == onto(A, acc, Laws.every(~A, ~one, M3.cells_items(cells))) : Maybe<&2, List<&2, A>>}:
  match cells:
    case V.JCons{+hd, +tl}:
      Equal.trans(Maybe<&2, List<&2, A>>,
        V.as_list.turn(A, V.as_list.go(~A, ~one, tl, V.as_list.add(A, one(hd), acc))),
        onto(A, V.as_list.add(A, one(hd), acc), Laws.every(~A, ~one, M3.cells_items(tl))),
        onto(A, acc, Laws.both(A, one(hd), Laws.every(~A, ~one, M3.cells_items(tl)))),
        go_every(~A, ~one, tl, V.as_list.add(A, one(hd), acc)),
        onto_add(A, one(hd), acc, Laws.every(~A, ~one, M3.cells_items(tl))))
    case V.JNull{}:
      turn_onto(A, acc)
    case V.JBool{b0}:
      turn_onto(A, acc)
    case V.JNum{r0}:
      turn_onto(A, acc)
    case V.JStr{s0}:
      turn_onto(A, acc)
    case V.JArr{c0}:
      turn_onto(A, acc)
    case V.JObj{p0}:
      turn_onto(A, acc)
    case V.JNil{}:
      turn_onto(A, acc)
    case V.JPair{k0, v0, r0}:
      turn_onto(A, acc)
    case V.JSpan{s0, n0}:
      turn_onto(A, acc)
    case V.JBind{s0, n0, v0, r0}:
      turn_onto(A, acc)

# with nothing before, what is read is the rest
law onto_nothing:
  for -A: Data
  for rest: Maybe<&2, List<&2, A>>
  {onto(A, Some{[]}, rest) == rest : Maybe<&2, List<&2, A>>}

def onto_nothing(A, rest):
  match rest:
    case None{}:
      {==}
    case Some{ys}:
      {==}

# as_list of an array is every item of it, or none
def arr_every(
  ~A: Data,
  ~one: V.Json -> Maybe<&2, A>,
  +cells: V.Json
) -> {V.as_list(~A, ~one, V.JArr{cells}) == Laws.every(~A, ~one, V.items(V.JArr{cells})) : Maybe<&2, List<&2, A>>}:
  %Equal.sym(List<&2, V.Json>, V.items(V.JArr{cells}), M3.cells_items(cells), M3.items_plain(cells)) :
    {V.as_list(~A, ~one, V.JArr{cells}) == Laws.every(~A, ~one, _) : Maybe<&2, List<&2, A>>}
  Equal.trans(Maybe<&2, List<&2, A>>, V.as_list(~A, ~one, V.JArr{cells}),
    onto(A, Some{[]}, Laws.every(~A, ~one, M3.cells_items(cells))), Laws.every(~A, ~one, M3.cells_items(cells)),
    go_every(~A, ~one, cells, Some{[]}), onto_nothing(A, Laws.every(~A, ~one, M3.cells_items(cells))))

# what as_list_arr says of one value
def reads(~A: Data, ~one: V.Json -> Maybe<&2, A>, val: V.Json) -> Type:
  +vv = val
  {V.as_list(~A, ~one, vv) == Laws.every(~A, ~one, V.items(vv)) : Maybe<&2, List<&2, A>>}

def Laws.as_list_arr(A, one, val, h_arr):
  match val:
    case V.JArr{+cells}:
      arr_every(~A, ~one, cells)
    case V.JNull{}:
      Empty.absurd(reads(~A, ~one, V.JNull{}), M2.false_true(h_arr))
    case V.JBool{b0}:
      Empty.absurd(reads(~A, ~one, V.JBool{b0}), M2.false_true(h_arr))
    case V.JNum{r0}:
      Empty.absurd(reads(~A, ~one, V.JNum{r0}), M2.false_true(h_arr))
    case V.JStr{s0}:
      Empty.absurd(reads(~A, ~one, V.JStr{s0}), M2.false_true(h_arr))
    case V.JObj{p0}:
      Empty.absurd(reads(~A, ~one, V.JObj{p0}), M2.false_true(h_arr))
    case V.JNil{}:
      Empty.absurd(reads(~A, ~one, V.JNil{}), M2.false_true(h_arr))
    case V.JCons{h0, t0}:
      Empty.absurd(reads(~A, ~one, V.JCons{h0, t0}), M2.false_true(h_arr))
    case V.JPair{k0, v0, r0}:
      Empty.absurd(reads(~A, ~one, V.JPair{k0, v0, r0}), M2.false_true(h_arr))
    case V.JSpan{s0, n0}:
      Empty.absurd(reads(~A, ~one, V.JSpan{s0, n0}), M2.false_true(h_arr))
    case V.JBind{s0, n0, v0, r0}:
      Empty.absurd(reads(~A, ~one, V.JBind{s0, n0, v0, r0}), M2.false_true(h_arr))

def Laws.as_list_not_arr(A, one, val, h_kind):
  match val:
    case V.JArr{cells}:
      Empty.absurd({V.as_list(~A, ~one, V.JArr{cells}) == None{} : Maybe<&2, List<&2, A>>},
        M1.true_false(h_kind))
    case V.JNull{}:
      {==}
    case V.JBool{_}:
      {==}
    case V.JNum{_}:
      {==}
    case V.JStr{_}:
      {==}
    case V.JObj{_}:
      {==}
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

# every element written reads back
def every_written(
  ~A: Data,
  ~put: A -> V.Json,
  ~one: V.Json -> Maybe<&2, A>,
  ~h_back: @elem: A -> {one(put(elem)) == Some{elem} : Maybe<&2, A>},
  xs: List<&2, A>
) -> {Laws.every(~A, ~one, L1.written(~A, ~put, xs)) == Some{xs} : Maybe<&2, List<&2, A>>}:
  match xs:
    case Nil{}:
      {==}
    case +hd <> +tl:
      %Equal.sym(Maybe<&2, A>, one(put(hd)), Some{hd}, h_back(hd)) :
        {Laws.both(A, _, Laws.every(~A, ~one, L1.written(~A, ~put, tl))) == Some{hd <> tl} : Maybe<&2, List<&2, A>>}
      %Equal.sym(Maybe<&2, List<&2, A>>, Laws.every(~A, ~one, L1.written(~A, ~put, tl)), Some{tl},
        every_written(~A, ~put, ~one, ~h_back, tl)) :
        {Laws.both(A, Some{hd}, _) == Some{hd <> tl} : Maybe<&2, List<&2, A>>}
      {==}

# what arr_of wrote is every element as `put` writes it
def as_list_written(
  ~A: Data,
  ~put: A -> V.Json,
  ~one: V.Json -> Maybe<&2, A>,
  +xs: List<&2, A>
) -> {V.as_list(~A, ~one, V.arr_of(~A, ~put, xs)) == Laws.every(~A, ~one, L1.written(~A, ~put, xs)) :
    Maybe<&2, List<&2, A>>}:
  %Equal.sym(V.Json, V.arr_of(~A, ~put, xs), V.arr(L1.written(~A, ~put, xs)), L1.arr_of_arr(~A, ~put, xs)) :
    {V.as_list(~A, ~one, _) == Laws.every(~A, ~one, L1.written(~A, ~put, xs)) : Maybe<&2, List<&2, A>>}
  %P2.items_arr_plain(L1.written(~A, ~put, xs)) :
    {V.as_list(~A, ~one, V.arr(L1.written(~A, ~put, xs))) == Laws.every(~A, ~one, _) : Maybe<&2, List<&2, A>>}
  arr_every(~A, ~one, V.reverse(V.arr.go(L1.written(~A, ~put, xs), V.JNil{}), V.JNil{}))

def Laws.as_list_arr_of(A, put, one, h_back, xs):
  Equal.trans(Maybe<&2, List<&2, A>>, V.as_list(~A, ~one, V.arr_of(~A, ~put, xs)),
    Laws.every(~A, ~one, L1.written(~A, ~put, xs)), Some{xs}, as_list_written(~A, ~put, ~one, xs),
    every_written(~A, ~put, ~one, ~h_back, xs))
