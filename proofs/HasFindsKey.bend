# proofs of laws/HasFindsKey.bend
import Base
import ../src/value.bend as V
import ../main.bend as Ezjson
import ../src/lazy.bend as Lazy
import ../laws/HasFindsKey.bend as Laws
import ./lemmas/ArrayLength.bend as M1
import ./lemmas/PlainCells.bend as M3
import ./lemmas/WellFormedCells.bend as M2

def Laws.has_not_obj(val, key, h_kind):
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
    case V.JObj{ps}:
      Empty.absurd({Ezjson.has(V.JObj{ps}, key) == False{} : Bool},
        M1.true_false(h_kind))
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

def Laws.has_empty(_key):
  {==}

# the first key is the one looked for
law has_hit_at:
  for +k2: String
  for -vv: V.Json
  for -one: V.Json
  for -two: V.Json
  for -ps: List<&1, String & V.Json>
  for +key: String
  for h_eq: {k2 == key : String}
  for got: M3.ends(k2, vv, one, two, ps, key)
  {V.has(V.JObj{one}, key) == True{} : Bool}

def has_hit_at(k2, vv, one, two, ps, key, h_eq, got):
  (two_eq, _more) = got
  (e1, _e2) = two_eq
  Equal.trans(Bool, V.has(V.JObj{one}, key), Lazy.stop(Bool, V.find.eq(k2, key), True{},
    _u => V.has.go(M3.obj_cells(ps), key)),
    True{},
    Equal.cong(V.Json, Bool, zz => V.has(V.JObj{zz}, key), one, V.JPair{k2, vv, M3.obj_cells(ps)}, e1),
    Equal.cong(Bool, Bool, zz => Lazy.stop(Bool, zz, True{}, _u => V.has.go(M3.obj_cells(ps), key)), V.find.eq(k2,
      key), True{},
      Equal.trans(Bool, V.find.eq(k2, key), V.find.eq(key, key), True{}, Equal.cong(String, Bool,
        zz => V.find.eq(zz, key), k2, key, h_eq), M2.find_eq_refl(key))))

def Laws.has_hit(k2, vv, ps, key, h_eq):
  has_hit_at(k2, vv, V.reverse(V.obj.go(ps, V.JPair{k2, vv, V.JNil{}}), V.JNil{}), V.reverse(V.obj.go(ps, V.JNil{}),
    V.JNil{}), ps, key, h_eq, M3.obj_ends(ps, V.JPair{k2, vv, V.JNil{}}, V.JNil{}, key, vv))

# the first key is not the one looked for
law has_miss_at:
  for +k2: String
  for -vv: V.Json
  for -one: V.Json
  for -two: V.Json
  for -ps: List<&1, String & V.Json>
  for +key: String
  for h_ne: {k2 != key : String}
  for got: M3.ends(k2, vv, one, two, ps, key)
  {V.has(V.JObj{one}, key) == V.has(V.JObj{two}, key) : Bool}

def has_miss_at(k2, vv, one, two, ps, key, h_ne, got):
  (two_eq, _more) = got
  (e1, e2) = two_eq
  Equal.trans(Bool, V.has(V.JObj{one}, key), Lazy.stop(Bool, V.find.eq(k2, key), True{},
    _u => V.has.go(M3.obj_cells(ps), key)),
    V.has(V.JObj{two}, key),
    Equal.cong(V.Json, Bool, zz => V.has(V.JObj{zz}, key), one, V.JPair{k2, vv, M3.obj_cells(ps)}, e1),
    Equal.trans(Bool, Lazy.stop(Bool, V.find.eq(k2, key), True{}, _u => V.has.go(M3.obj_cells(ps), key)),
      V.has.go(M3.obj_cells(ps), key),
      V.has(V.JObj{two}, key),
      Equal.cong(Bool, Bool, zz => Lazy.stop(Bool, zz, True{}, _u => V.has.go(M3.obj_cells(ps), key)), V.find.eq(k2,
        key), False{},
        M2.find_eq_false(k2, key,
        h_ne)),
      Equal.sym(Bool, V.has(V.JObj{two}, key), V.has.go(M3.obj_cells(ps), key), Equal.cong(V.Json, Bool,
        zz => V.has(V.JObj{zz}, key), two, M3.obj_cells(ps), e2))))

def Laws.has_miss(k2, vv, ps, key, h_ne):
  has_miss_at(k2, vv, V.reverse(V.obj.go(ps, V.JPair{k2, vv, V.JNil{}}), V.JNil{}), V.reverse(V.obj.go(ps, V.JNil{}),
    V.JNil{}), ps, key, h_ne, M3.obj_ends(ps, V.JPair{k2, vv, V.JNil{}}, V.JNil{}, key, vv))
