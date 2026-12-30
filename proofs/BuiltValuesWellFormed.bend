# proofs of laws/BuiltValuesWellFormed.bend
import Base
import ../src/value.bend as V
import ../src/lazy.bend as Lazy
import ../laws/BuiltValuesWellFormed.bend as Laws
import ./lemmas/LexemeOrder.bend as M1
import ./lemmas/ParserStateCloses.bend as M2
import ./lemmas/PlainCells.bend as M3
import ../src/facts.bend as Facts

def Laws.wf_scalars(_flag, _txt):
  {==}

# num.go builds a well-formed value whatever its check answered
law wf_num_go:
  for +txt: String
  for ok: Bool
  for h_ok: {V.num.ok(txt) == ok : Bool}
  {V.wf(V.num.go(txt, ok)) == True{} : Bool}

def wf_num_go(_txt, ok, h_ok):
  match ok:
    case True{}:
      h_ok
    case False{}:
      {==}

def Laws.wf_num(txt):
  wf_num_go(txt, V.num.ok(txt), {==})

# the cells arr builds from well-formed values are a well-formed array
law wf_arr_go:
  for +xs: List<&2, V.Json>
  for +h_all: {Laws.all_wf(xs) == True{} : Bool}
  {V.wf.go(Facts.arr_cells(xs), V.WArr{}) == True{} : Bool}

def wf_arr_go(xs, h_all):
  match xs:
    case Nil{}:
      {==}
    case hd <> tl:
      hl = Equal.sym(Bool, V.wf(hd), True{}, M1.and_left(V.wf(hd), Laws.all_wf(tl), h_all))
      %hl : {Lazy.stop(Bool, Bool.not(_), False{}, _u => V.wf.go(Facts.arr_cells(tl), V.WArr{})) == True{} : Bool}
      wf_arr_go(tl, M1.and_right(V.wf(hd), Laws.all_wf(tl), h_all))

# the same of the array
law wf_arr_plain:
  for +xs: List<&2, V.Json>
  for h_all: {Laws.all_wf(xs) == True{} : Bool}
  {V.wf(V.arr(xs)) == True{} : Bool}

def wf_arr_plain(xs, h_all):
  ea = Equal.sym(V.Json, V.arr(xs), V.JArr{Facts.arr_cells(xs)}, M3.arr_plain(xs))
  %ea : {V.wf(_) == True{} : Bool}
  wf_arr_go(xs, h_all)

def Laws.wf_arr(xs, h_all):
  wf_arr_plain(xs, h_all)

# the pairs' cells turned around are the plain ones, and those are well-formed
def wf_obj_goal(ps: List<&1, String & V.Json>, acc: V.Json) -> Type:
  ({V.reverse(V.obj.go(ps, acc), V.JNil{}) == V.reverse(acc, M3.obj_cells(ps)) : V.Json}
    & {V.wf.go(M3.obj_cells(ps), V.WObj{}) == True{} : Bool})

# one pair more, its value well-formed
law wf_obj_both:
  for -kk: String
  for -vv: V.Json
  for -tl: List<&1, String & V.Json>
  for -acc: V.Json
  for el: {V.wf(vv) == True{} : Bool}
  for ih: wf_obj_goal(tl, V.JPair{kk, vv, acc})
  wf_obj_goal((kk, vv) <> tl, acc)

def wf_obj_both(kk, vv, tl, acc, el, ih):
  (et, ew) = ih
  (et, Equal.trans(Bool, V.wf.go(M3.obj_cells((kk, vv) <> tl), V.WObj{}), V.wf.go(M3.obj_cells(tl), V.WObj{}), True{},
    Equal.cong(Bool, Bool, zz => Lazy.stop(Bool, Bool.not(zz), False{}, _u => V.wf.go(M3.obj_cells(tl), V.WObj{})),
      V.wf(vv), True{}, el), ew))

# one step of wf_obj_go: the head's value, and the rest by the hypothesis ih
law wf_obj_cons:
  for -kk: String
  for -vv: V.Json
  for -tl: List<&1, String & V.Json>
  for -acc: V.Json
  for got: ({V.wf(vv) == True{} : Bool} & {Laws.all_wf_pairs(tl) == True{} : Bool})
  for ih: {Laws.all_wf_pairs(tl) == True{} : Bool} -> wf_obj_goal(tl, V.JPair{kk, vv, acc})
  wf_obj_goal((kk, vv) <> tl, acc)

def wf_obj_cons(kk, vv, tl, acc, got, ih):
  (el, er) = got
  wf_obj_both(kk, vv, tl, acc, el, ih(er))

# the cells obj builds from well-formed values are a well-formed object
law wf_obj_go:
  for ps: List<&1, String & V.Json>
  for -acc: V.Json
  for h_all: {Laws.all_wf_pairs(ps) == True{} : Bool}
  wf_obj_goal(ps, acc)

def wf_obj_go(ps, acc, h_all):
  match ps:
    case Nil{}:
      ({==}, {==})
    case (kk, vv) <> tl:
      wf_obj_cons(kk, vv, tl, acc, M1.and_both(V.wf(vv), Laws.all_wf_pairs(tl), h_all),
        hh => wf_obj_go(tl, V.JPair{kk, vv, acc}, hh))

# an object whose cells are known to be plain well-formed ones
law wf_obj_top:
  for -cells: V.Json
  for -plain: V.Json
  for got: ({cells == plain : V.Json} & {V.wf.go(plain, V.WObj{}) == True{} : Bool})
  {V.wf.go(cells, V.WObj{}) == True{} : Bool}

def wf_obj_top(cells, plain, got):
  (et, ew) = got
  Equal.trans(Bool, V.wf.go(cells, V.WObj{}), V.wf.go(plain, V.WObj{}), True{}, Equal.cong(V.Json, Bool,
    zz => V.wf.go(zz, V.WObj{}), cells, plain, et), ew)

def Laws.wf_obj(ps, h_all):
  wf_obj_top(V.reverse(V.obj.go(ps, V.JNil{}), V.JNil{}), M3.obj_cells(ps), wf_obj_go(ps, V.JNil{}, h_all))
