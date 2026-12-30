# proofs of laws/SetChangesOneMember.bend
import Base
import ../src/value.bend as V
import ../src/lazy.bend as Lazy
import ../main.bend as Ezjson
import ../laws/SetChangesOneMember.bend as Laws
import ../laws/defs/Members.bend as D2
import ../laws/defs/ObjectTest.bend as D1
import ./lemmas/ArrayLength.bend as M1
import ./lemmas/KeySearch.bend as M5
import ./lemmas/LexemeOrder.bend as M2
import ./lemmas/ObjectCells.bend as M3
import ./lemmas/WellFormedCells.bend as M4

# --- the key search, on one cell ---

# a search that has its cell gives that cell's value
law find_hit:
  for rest: V.Json
  for -key: String
  for -val: V.Json
  {V.find.at(rest, key, True{}, val) == val : V.Json}

def find_hit(rest, _key, _val):
  match rest:
    case V.JNull{}:
      {==}
    case V.JBool{_}:
      {==}
    case V.JNum{_}:
      {==}
    case V.JStr{_}:
      {==}
    case V.JArr{_}:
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

# a search that missed a cell goes on in the cells after it
law find_miss:
  for rest: V.Json
  for -key: String
  for -val: V.Json
  {V.find.at(rest, key, False{}, val) == V.find(rest, key) : V.Json}

def find_miss(rest, _key, _val):
  match rest:
    case V.JNull{}:
      {==}
    case V.JBool{_}:
      {==}
    case V.JNum{_}:
      {==}
    case V.JStr{_}:
      {==}
    case V.JArr{_}:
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

# two chains that read the same after a cell read the same with it
law find_after:
  for hit: Bool
  for +one: V.Json
  for +two: V.Json
  for +key: String
  for +val: V.Json
  for same: {V.find(one, key) == V.find(two, key) : V.Json}
  {V.find.at(one, key, hit, val) == V.find.at(two, key, hit, val) : V.Json}

def find_after(hit, one, two, key, val, same):
  match hit:
    case True{}:
      Equal.trans(V.Json, V.find.at(one, key, True{}, val), val, V.find.at(two, key, True{}, val),
        find_hit(one, key, val),
        Equal.sym(V.Json, V.find.at(two, key, True{}, val), val, find_hit(two, key, val)))
    case False{}:
      Equal.trans(V.Json, V.find.at(one, key, False{}, val), V.find(one, key), V.find.at(two, key, False{}, val),
        find_miss(one, key, val),
        Equal.trans(V.Json, V.find(one, key), V.find(two, key), V.find.at(two, key, False{}, val), same,
          Equal.sym(V.Json, V.find.at(two, key, False{}, val), V.find(two, key), find_miss(two, key, val))))

# --- the name that was set ---

# the cell with the name, or the ones after it, read as the new value: `hit` is
# whether the first cell has the name, `yes` and `no` its cells set and passed
law get_at:
  for hit: Bool
  for +key: String
  for +new: V.Json
  for +val: V.Json
  for +rest: V.Json
  for +went: V.Json
  for ih: {V.find(went, key) == new : V.Json}
  {Lazy.pick(V.Json, hit, _u => V.find.at(rest, key, hit, new), _u => V.find.at(went, key, hit, val)) == new : V.Json}

def get_at(hit, key, new, val, rest, went, ih):
  match hit:
    case True{}:
      find_hit(rest, key, new)
    case False{}:
      Equal.trans(V.Json, V.find.at(went, key, False{}, val), V.find(went, key), new, find_miss(went, key, val), ih)

# a search in a choice of cells is the choice of the searches
law find_pick:
  for hit: Bool
  for -key: String
  for -yes: V.Json
  for -no: V.Json
  {V.find(Lazy.pick(V.Json, hit, _u => yes, _u => no), key) ==
    Lazy.pick(V.Json, hit, _u => V.find(yes, key), _u => V.find(no, key)) : V.Json}

def find_pick(hit, _key, _yes, _no):
  match hit:
    case True{}:
      {==}
    case False{}:
      {==}

# the name reads as the new value in the plain cells
law cells_get:
  for +cells: V.Json
  for +key: String
  for +new: V.Json
  {V.find(M3.cells_set(cells, key, new), key) == new : V.Json}

# the last cell, which has the name
law last_get:
  for +key: String
  for +new: V.Json
  {V.find(V.JPair{key, new, V.JNil{}}, key) == new : V.Json}

def last_get(key, new):
  Equal.cong(Bool, V.Json, zz => V.find.at(V.JNil{}, key, zz, new), V.find.eq(key, key), True{},
    M4.find_eq_refl(key))

def cells_get(cells, key, new):
  match cells:
    case V.JNull{}:
      last_get(key, new)
    case V.JBool{_}:
      last_get(key, new)
    case V.JNum{_}:
      last_get(key, new)
    case V.JStr{_}:
      last_get(key, new)
    case V.JArr{_}:
      last_get(key, new)
    case V.JObj{_}:
      last_get(key, new)
    case V.JNil{}:
      last_get(key, new)
    case V.JCons{_, _}:
      last_get(key, new)
    case V.JPair{+k2, +val, +rest}:
      Equal.trans(V.Json, V.find(M3.cells_set(V.JPair{k2, val, rest}, key, new), key),
        Lazy.pick(V.Json, V.find.eq(k2, key), _u => V.find(V.JPair{k2, new, rest}, key),
          _u => V.find(V.JPair{k2, val, M3.cells_set(rest, key, new)}, key)), new,
        find_pick(V.find.eq(k2, key), key, V.JPair{k2, new, rest}, V.JPair{k2, val, M3.cells_set(rest, key, new)}),
        get_at(V.find.eq(k2, key), key, new, val, rest, M3.cells_set(rest, key, new), cells_get(rest, key, new)))
    case V.JSpan{_, _}:
      last_get(key, new)
    case V.JBind{+src, +nn, +val, +rest}:
      Equal.trans(V.Json, V.find(M3.cells_set(V.JBind{src, nn, val, rest}, key, new), key),
        Lazy.pick(V.Json, V.span.eq(src, nn, key), _u => V.find(V.JBind{src, nn, new, rest}, key),
          _u => V.find(V.JBind{src, nn, val, M3.cells_set(rest, key, new)}, key)), new,
        find_pick(V.span.eq(src, nn, key), key, V.JBind{src, nn, new, rest},
          V.JBind{src, nn, val, M3.cells_set(rest, key, new)}),
        get_at(V.span.eq(src, nn, key), key, new, val, rest, M3.cells_set(rest, key, new), cells_get(rest, key, new)))

# what set_get says of a value
def get_goal(val: V.Json, key: String, new: V.Json) -> Type:
  {Ezjson.get(Ezjson.set(val, key, new), key) == new : V.Json}

def Laws.set_get(val, key, new, h_obj):
  match val:
    case V.JNull{}:
      Empty.absurd(get_goal(V.JNull{}, key, new), M2.false_true(h_obj))
    case V.JBool{b0}:
      Empty.absurd(get_goal(V.JBool{b0}, key, new), M2.false_true(h_obj))
    case V.JNum{r0}:
      Empty.absurd(get_goal(V.JNum{r0}, key, new), M2.false_true(h_obj))
    case V.JStr{s0}:
      Empty.absurd(get_goal(V.JStr{s0}, key, new), M2.false_true(h_obj))
    case V.JArr{c0}:
      Empty.absurd(get_goal(V.JArr{c0}, key, new), M2.false_true(h_obj))
    case V.JObj{+cells}:
      Equal.trans(V.Json, V.get(V.set(V.JObj{cells}, key, new), key), V.find(M3.cells_set(cells, key, new), key), new,
        Equal.cong(V.Json, V.Json, zz => V.get(zz, key), V.set(V.JObj{cells}, key, new),
          V.JObj{M3.cells_set(cells, key, new)}, M3.set_plain(cells, key, new)), cells_get(cells, key, new))
    case V.JNil{}:
      Empty.absurd(get_goal(V.JNil{}, key, new), M2.false_true(h_obj))
    case V.JCons{h0, t0}:
      Empty.absurd(get_goal(V.JCons{h0, t0}, key, new), M2.false_true(h_obj))
    case V.JPair{k0, v0, r0}:
      Empty.absurd(get_goal(V.JPair{k0, v0, r0}, key, new), M2.false_true(h_obj))
    case V.JSpan{s0, n0}:
      Empty.absurd(get_goal(V.JSpan{s0, n0}, key, new), M2.false_true(h_obj))
    case V.JBind{s0, n0, v0, r0}:
      Empty.absurd(get_goal(V.JBind{s0, n0, v0, r0}, key, new), M2.false_true(h_obj))

# --- every other name ---

# a name that is `key`, as find_eq_sound says it, is not the other one
law name_clash_at:
  for +name: String
  for +key: String
  for +other: String
  for h_off: {V.find.eq(key, other) == False{} : Bool}
  for got: ({True{} == True{} : Bool} & {name == key : String})
  {V.find.eq(name, other) == False{} : Bool}

def name_clash_at(name, key, other, h_off, got):
  (_same, is_key) = got
  Equal.trans(Bool, V.find.eq(name, other), V.find.eq(key, other), False{},
    Equal.cong(String, Bool, zz => V.find.eq(zz, other), name, key, is_key), h_off)

# a name that is `key` is not the other one
law name_clash:
  for +name: String
  for +key: String
  for +other: String
  for h_off: {V.find.eq(key, other) == False{} : Bool}
  for h_on: {V.find.eq(name, key) == True{} : Bool}
  {V.find.eq(name, other) == False{} : Bool}

def name_clash(name, key, other, h_off, h_on):
  name_clash_at(name, key, other, h_off, M4.find_eq_sound(name, key, True{}, h_on))

# the same of a name that is a span
law span_clash:
  for +src: String
  for +nn: U32
  for +key: String
  for +other: String
  for h_off: {V.find.eq(key, other) == False{} : Bool}
  for h_on: {V.span.eq(src, nn, key) == True{} : Bool}
  {V.span.eq(src, nn, other) == False{} : Bool}

def span_clash(src, nn, key, other, h_off, h_on):
  Equal.trans(Bool, V.span.eq(src, nn, other), V.find.eq(V.span.str(src, nn, U32.is_zero(nn)), other), False{},
    M5.span_find(src, nn, other),
    name_clash(V.span.str(src, nn, U32.is_zero(nn)), key, other, h_off,
      Equal.trans(Bool, V.find.eq(V.span.str(src, nn, U32.is_zero(nn)), key), V.span.eq(src, nn, key), True{},
        Equal.sym(Bool, V.span.eq(src, nn, key), V.find.eq(V.span.str(src, nn, U32.is_zero(nn)), key),
          M5.span_find(src, nn, key)), h_on)))

# a cell without the name reads the same whatever its value is
law off_same:
  for has: Bool
  for +rest: V.Json
  for +other: String
  for +one: V.Json
  for +two: V.Json
  for h_off: {has == False{} : Bool}
  {V.find.at(rest, other, has, one) == V.find.at(rest, other, has, two) : V.Json}

def off_same(has, rest, other, one, two, h_off):
  match has:
    case True{}:
      Empty.absurd({V.find.at(rest, other, True{}, one) == V.find.at(rest, other, True{}, two) : V.Json},
        M1.true_false(h_off))
    case False{}:
      Equal.trans(V.Json, V.find.at(rest, other, False{}, one), V.find(rest, other),
        V.find.at(rest, other, False{}, two), find_miss(rest, other, one),
        Equal.sym(V.Json, V.find.at(rest, other, False{}, two), V.find(rest, other), find_miss(rest, other, two)))

# the other name in a cell and the ones after it: `hit` is whether the cell has
# the name that is set, `has` whether it has the other
law other_at:
  for hit: Bool
  for +has: Bool
  for +other: String
  for +new: V.Json
  for +val: V.Json
  for +rest: V.Json
  for +went: V.Json
  for clash: ({hit == True{} : Bool} -> {has == False{} : Bool})
  for ih: {V.find(went, other) == V.find(rest, other) : V.Json}
  {Lazy.pick(V.Json, hit, _u => V.find.at(rest, other, has, new), _u => V.find.at(went, other, has, val)) ==
    V.find.at(rest, other, has, val) : V.Json}

def other_at(hit, has, other, new, val, rest, went, clash, ih):
  match hit:
    case True{}:
      off_same(has, rest, other, new, val, clash({==}))
    case False{}:
      find_after(has, went, rest, other, val, ih)

# the last cell, which has the name that is set
law last_other:
  for +key: String
  for +new: V.Json
  for +other: String
  for h_off: {V.find.eq(key, other) == False{} : Bool}
  {V.find(V.JPair{key, new, V.JNil{}}, other) == V.JNull{} : V.Json}

def last_other(key, new, other, h_off):
  Equal.cong(Bool, V.Json, zz => V.find.at(V.JNil{}, other, zz, new), V.find.eq(key, other), False{}, h_off)

# every other name reads the same in the plain cells
law cells_other:
  for +cells: V.Json
  for +key: String
  for +new: V.Json
  for +other: String
  for +h_off: {V.find.eq(key, other) == False{} : Bool}
  {V.find(M3.cells_set(cells, key, new), other) == V.find(cells, other) : V.Json}

def cells_other(cells, key, new, other, h_off):
  match cells:
    case V.JNull{}:
      last_other(key, new, other, h_off)
    case V.JBool{_}:
      last_other(key, new, other, h_off)
    case V.JNum{_}:
      last_other(key, new, other, h_off)
    case V.JStr{_}:
      last_other(key, new, other, h_off)
    case V.JArr{_}:
      last_other(key, new, other, h_off)
    case V.JObj{_}:
      last_other(key, new, other, h_off)
    case V.JNil{}:
      last_other(key, new, other, h_off)
    case V.JCons{_, _}:
      last_other(key, new, other, h_off)
    case V.JPair{+k2, +val, +rest}:
      Equal.trans(V.Json, V.find(M3.cells_set(V.JPair{k2, val, rest}, key, new), other),
        Lazy.pick(V.Json, V.find.eq(k2, key), _u => V.find(V.JPair{k2, new, rest}, other),
          _u => V.find(V.JPair{k2, val, M3.cells_set(rest, key, new)}, other)), V.find(V.JPair{k2, val, rest}, other),
        find_pick(V.find.eq(k2, key), other, V.JPair{k2, new, rest}, V.JPair{k2, val, M3.cells_set(rest, key, new)}),
        other_at(V.find.eq(k2, key), V.find.eq(k2, other), other, new, val, rest, M3.cells_set(rest, key, new),
          h_on => name_clash(k2, key, other, h_off, h_on), cells_other(rest, key, new, other, h_off)))
    case V.JSpan{_, _}:
      last_other(key, new, other, h_off)
    case V.JBind{+src, +nn, +val, +rest}:
      Equal.trans(V.Json, V.find(M3.cells_set(V.JBind{src, nn, val, rest}, key, new), other),
        Lazy.pick(V.Json, V.span.eq(src, nn, key), _u => V.find(V.JBind{src, nn, new, rest}, other),
          _u => V.find(V.JBind{src, nn, val, M3.cells_set(rest, key, new)}, other)),
        V.find(V.JBind{src, nn, val, rest}, other),
        find_pick(V.span.eq(src, nn, key), other, V.JBind{src, nn, new, rest},
          V.JBind{src, nn, val, M3.cells_set(rest, key, new)}),
        other_at(V.span.eq(src, nn, key), V.span.eq(src, nn, other), other, new, val, rest,
          M3.cells_set(rest, key, new), h_on => span_clash(src, nn, key, other, h_off, h_on),
          cells_other(rest, key, new, other, h_off)))

def Laws.set_get_other(val, key, new, other, h_ne):
  match val:
    case V.JNull{}:
      {==}
    case V.JBool{_}:
      {==}
    case V.JNum{_}:
      {==}
    case V.JStr{_}:
      {==}
    case V.JArr{_}:
      {==}
    case V.JObj{+cells}:
      Equal.trans(V.Json, V.get(V.set(V.JObj{cells}, key, new), other), V.find(M3.cells_set(cells, key, new), other),
        V.find(cells, other),
        Equal.cong(V.Json, V.Json, zz => V.get(zz, other), V.set(V.JObj{cells}, key, new),
          V.JObj{M3.cells_set(cells, key, new)}, M3.set_plain(cells, key, new)),
        cells_other(cells, key, new, other, M4.find_eq_false(key, other, h_ne)))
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

# --- the names ---

# a name in front of the others, with `key` after them or not
law with_cons:
  for there: Bool
  for -name: String
  for -names: List<&2, String>
  for -key: String
  {name <> Laws.with(there, names, key) == Laws.with(there, name <> names, key) : List<&2, String>}

def with_cons(there, _name, _names, _key):
  match there:
    case True{}:
      {==}
    case False{}:
      {==}

# the names of a choice of cells are the choice of the names
law names_pick:
  for hit: Bool
  for -yes: V.Json
  for -no: V.Json
  {D2.names(M3.cells_members(Lazy.pick(V.Json, hit, _u => yes, _u => no))) ==
    Lazy.pick(List<&2, String>, hit, _u => D2.names(M3.cells_members(yes)), _u => D2.names(M3.cells_members(no))) :
    List<&2, String>}

def names_pick(hit, _yes, _no):
  match hit:
    case True{}:
      {==}
    case False{}:
      {==}

# the names of a cell and the ones after it: `hit` is whether the cell has the
# name that is set, `there` whether one after it has
law names_at:
  for hit: Bool
  for +there: Bool
  for +name: String
  for +names: List<&2, String>
  for +key: String
  for +went: List<&2, String>
  for ih: {went == Laws.with(there, names, key) : List<&2, String>}
  {Lazy.pick(List<&2, String>, hit, _u => name <> names, _u => name <> went) ==
    Laws.with(Lazy.stop(Bool, hit, True{}, _u => there), name <> names, key) : List<&2, String>}

def names_at(hit, there, name, names, key, went, ih):
  match hit:
    case True{}:
      {==}
    case False{}:
      Equal.trans(List<&2, String>, name <> went, name <> Laws.with(there, names, key),
        Laws.with(there, name <> names, key),
        Equal.cong(List<&2, String>, List<&2, String>, zz => name <> zz, went, Laws.with(there, names, key), ih),
        with_cons(there, name, names, key))

# the names of the plain cells
law cells_names:
  for +cells: V.Json
  for +key: String
  for +new: V.Json
  {D2.names(M3.cells_members(M3.cells_set(cells, key, new))) ==
    Laws.with(V.has.go(cells, key), D2.names(M3.cells_members(cells)), key) : List<&2, String>}

def cells_names(cells, key, new):
  match cells:
    case V.JNull{}:
      {==}
    case V.JBool{_}:
      {==}
    case V.JNum{_}:
      {==}
    case V.JStr{_}:
      {==}
    case V.JArr{_}:
      {==}
    case V.JObj{_}:
      {==}
    case V.JNil{}:
      {==}
    case V.JCons{_, _}:
      {==}
    case V.JPair{+k2, +val, +rest}:
      Equal.trans(List<&2, String>, D2.names(M3.cells_members(M3.cells_set(V.JPair{k2, val, rest}, key, new))),
        Lazy.pick(List<&2, String>, V.find.eq(k2, key), _u => k2 <> D2.names(M3.cells_members(rest)),
          _u => k2 <> D2.names(M3.cells_members(M3.cells_set(rest, key, new)))),
        Laws.with(V.has.go(V.JPair{k2, val, rest}, key), k2 <> D2.names(M3.cells_members(rest)), key),
        names_pick(V.find.eq(k2, key), V.JPair{k2, new, rest}, V.JPair{k2, val, M3.cells_set(rest, key, new)}),
        names_at(V.find.eq(k2, key), V.has.go(rest, key), k2, D2.names(M3.cells_members(rest)), key,
          D2.names(M3.cells_members(M3.cells_set(rest, key, new))), cells_names(rest, key, new)))
    case V.JSpan{_, _}:
      {==}
    case V.JBind{+src, +nn, +val, +rest}:
      Equal.trans(List<&2, String>, D2.names(M3.cells_members(M3.cells_set(V.JBind{src, nn, val, rest}, key, new))),
        Lazy.pick(List<&2, String>, V.span.eq(src, nn, key),
          _u => V.span.text(src, nn) <> D2.names(M3.cells_members(rest)),
          _u => V.span.text(src, nn) <> D2.names(M3.cells_members(M3.cells_set(rest, key, new)))),
        Laws.with(V.has.go(V.JBind{src, nn, val, rest}, key),
          V.span.text(src, nn) <> D2.names(M3.cells_members(rest)), key),
        names_pick(V.span.eq(src, nn, key), V.JBind{src, nn, new, rest},
          V.JBind{src, nn, val, M3.cells_set(rest, key, new)}),
        names_at(V.span.eq(src, nn, key), V.has.go(rest, key), V.span.text(src, nn),
          D2.names(M3.cells_members(rest)), key, D2.names(M3.cells_members(M3.cells_set(rest, key, new))),
          cells_names(rest, key, new)))

# what set_names says of a value
def names_goal(+val: V.Json, +key: String, new: V.Json) -> Type:
  {D2.names(Ezjson.members(Ezjson.set(val, key, new))) ==
    Laws.with(Ezjson.has(val, key), D2.names(Ezjson.members(val)), key) : List<&2, String>}

# set_names over an object's plain cells
law object_names:
  for +cells: V.Json
  for +key: String
  for +new: V.Json
  names_goal(V.JObj{cells}, key, new)

def object_names(cells, key, new):
  es = Equal.sym(V.Json, V.set(V.JObj{cells}, key, new), V.JObj{M3.cells_set(cells, key, new)},
    M3.set_plain(cells, key, new))
  %es : {D2.names(V.members(_)) == Laws.with(V.has.go(cells, key), D2.names(V.members(V.JObj{cells})), key) :
    List<&2, String>}
  em = Equal.sym(List<&2, V.Member()>, V.members(V.JObj{M3.cells_set(cells, key, new)}),
    M3.cells_members(M3.cells_set(cells, key, new)), M3.members_plain(M3.cells_set(cells, key, new)))
  %em : {D2.names(_) == Laws.with(V.has.go(cells, key), D2.names(V.members(V.JObj{cells})), key) : List<&2, String>}
  eo = Equal.sym(List<&2, V.Member()>, V.members(V.JObj{cells}), M3.cells_members(cells), M3.members_plain(cells))
  %eo : {D2.names(M3.cells_members(M3.cells_set(cells, key, new))) ==
    Laws.with(V.has.go(cells, key), D2.names(_), key) : List<&2, String>}
  cells_names(cells, key, new)

def Laws.set_names(val, key, new, h_obj):
  match val:
    case V.JNull{}:
      Empty.absurd(names_goal(V.JNull{}, key, new), M2.false_true(h_obj))
    case V.JBool{b0}:
      Empty.absurd(names_goal(V.JBool{b0}, key, new), M2.false_true(h_obj))
    case V.JNum{r0}:
      Empty.absurd(names_goal(V.JNum{r0}, key, new), M2.false_true(h_obj))
    case V.JStr{s0}:
      Empty.absurd(names_goal(V.JStr{s0}, key, new), M2.false_true(h_obj))
    case V.JArr{c0}:
      Empty.absurd(names_goal(V.JArr{c0}, key, new), M2.false_true(h_obj))
    case V.JObj{+cells}:
      object_names(cells, key, new)
    case V.JNil{}:
      Empty.absurd(names_goal(V.JNil{}, key, new), M2.false_true(h_obj))
    case V.JCons{h0, t0}:
      Empty.absurd(names_goal(V.JCons{h0, t0}, key, new), M2.false_true(h_obj))
    case V.JPair{k0, v0, r0}:
      Empty.absurd(names_goal(V.JPair{k0, v0, r0}, key, new), M2.false_true(h_obj))
    case V.JSpan{s0, n0}:
      Empty.absurd(names_goal(V.JSpan{s0, n0}, key, new), M2.false_true(h_obj))
    case V.JBind{s0, n0, v0, r0}:
      Empty.absurd(names_goal(V.JBind{s0, n0, v0, r0}, key, new), M2.false_true(h_obj))

# --- well-formed ---

# a well-formed value in front of well-formed cells
law cell_wf:
  for +val: V.Json
  for -rest: V.Json
  for hv: {V.wf.go(val, V.WVal{}) == True{} : Bool}
  for hr: {V.wf.go(rest, V.WObj{}) == True{} : Bool}
  {Lazy.stop(Bool, Bool.not(V.wf.go(val, V.WVal{})), False{}, _u => V.wf.go(rest, V.WObj{})) == True{} : Bool}

def cell_wf(val, rest, hv, hr):
  hs = Equal.sym(Bool, V.wf.go(val, V.WVal{}), True{}, hv)
  %hs : {Lazy.stop(Bool, Bool.not(_), False{}, _u => V.wf.go(rest, V.WObj{})) == True{} : Bool}
  hr

# a choice of well-formed cells is well-formed
law pick_wf:
  for hit: Bool
  for -yes: V.Json
  for -no: V.Json
  for hy: {V.wf.go(yes, V.WObj{}) == True{} : Bool}
  for hn: {V.wf.go(no, V.WObj{}) == True{} : Bool}
  {V.wf.go(Lazy.pick(V.Json, hit, _u => yes, _u => no), V.WObj{}) == True{} : Bool}

def pick_wf(hit, _yes, _no, hy, hn):
  match hit:
    case True{}:
      hy
    case False{}:
      hn

# the plain cells stay well-formed
law cells_wf:
  for +cells: V.Json
  for +key: String
  for +new: V.Json
  for +h_wf: {V.wf.go(cells, V.WObj{}) == True{} : Bool}
  for +h_new: {V.wf.go(new, V.WVal{}) == True{} : Bool}
  {V.wf.go(M3.cells_set(cells, key, new), V.WObj{}) == True{} : Bool}

def cells_wf(cells, key, new, h_wf, h_new):
  match cells:
    case V.JNull{}:
      cell_wf(new, V.JNil{}, h_new, {==})
    case V.JBool{_}:
      cell_wf(new, V.JNil{}, h_new, {==})
    case V.JNum{_}:
      cell_wf(new, V.JNil{}, h_new, {==})
    case V.JStr{_}:
      cell_wf(new, V.JNil{}, h_new, {==})
    case V.JArr{_}:
      cell_wf(new, V.JNil{}, h_new, {==})
    case V.JObj{_}:
      cell_wf(new, V.JNil{}, h_new, {==})
    case V.JNil{}:
      cell_wf(new, V.JNil{}, h_new, {==})
    case V.JCons{_, _}:
      cell_wf(new, V.JNil{}, h_new, {==})
    case V.JPair{+k2, +val, +rest}:
      +hv = M2.stop_l(V.wf.go(val, V.WVal{}), V.wf.go(rest, V.WObj{}), h_wf)
      +hr = M2.stop_r(V.wf.go(val, V.WVal{}), V.wf.go(rest, V.WObj{}), h_wf)
      pick_wf(V.find.eq(k2, key), V.JPair{k2, new, rest}, V.JPair{k2, val, M3.cells_set(rest, key, new)},
        cell_wf(new, rest, h_new, hr),
        cell_wf(val, M3.cells_set(rest, key, new), hv, cells_wf(rest, key, new, hr, h_new)))
    case V.JSpan{_, _}:
      cell_wf(new, V.JNil{}, h_new, {==})
    case V.JBind{+src, +nn, +val, +rest}:
      +hv = M2.stop_l(V.wf.go(val, V.WVal{}), V.wf.go(rest, V.WObj{}), h_wf)
      +hr = M2.stop_r(V.wf.go(val, V.WVal{}), V.wf.go(rest, V.WObj{}), h_wf)
      pick_wf(V.span.eq(src, nn, key), V.JBind{src, nn, new, rest},
        V.JBind{src, nn, val, M3.cells_set(rest, key, new)}, cell_wf(new, rest, h_new, hr),
        cell_wf(val, M3.cells_set(rest, key, new), hv, cells_wf(rest, key, new, hr, h_new)))

def Laws.set_wf(val, key, new, h_wf, h_new):
  match val:
    case V.JNull{}:
      h_wf
    case V.JBool{_}:
      h_wf
    case V.JNum{_}:
      h_wf
    case V.JStr{_}:
      h_wf
    case V.JArr{_}:
      h_wf
    case V.JObj{+cells}:
      Equal.trans(Bool, V.wf(V.set(V.JObj{cells}, key, new)), V.wf(V.JObj{M3.cells_set(cells, key, new)}), True{},
        Equal.cong(V.Json, Bool, zz => V.wf(zz), V.set(V.JObj{cells}, key, new), V.JObj{M3.cells_set(cells, key, new)},
          M3.set_plain(cells, key, new)), cells_wf(cells, key, new, h_wf, h_new))
    case V.JNil{}:
      h_wf
    case V.JCons{_, _}:
      h_wf
    case V.JPair{_, _, _}:
      h_wf
    case V.JSpan{_, _}:
      h_wf
    case V.JBind{_, _, _, _}:
      h_wf

# --- no object ---

def Laws.set_not_obj(val, key, new, h_kind):
  match val:
    case V.JNull{}:
      {==}
    case V.JBool{_}:
      {==}
    case V.JNum{_}:
      {==}
    case V.JStr{_}:
      {==}
    case V.JArr{_}:
      {==}
    case V.JObj{p0}:
      Empty.absurd({Ezjson.set(V.JObj{p0}, key, new) == V.JObj{p0} : V.Json}, M1.true_false(h_kind))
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
