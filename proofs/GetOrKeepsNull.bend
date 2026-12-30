# proofs of laws/GetOrKeepsNull.bend
import Base
import ../src/value.bend as V
import ../main.bend as Ezjson
import ../src/lazy.bend as Lazy
import ../laws/GetOrKeepsNull.bend as Laws
import ./lemmas/WellFormedCells.bend as M2

# the two searches and has, from any pair on: `eq` says the pending one matches
law search_at:
  for +rest: V.Json
  for +key: String
  for eq: Bool
  for +vv: V.Json
  {V.lookup.at(rest, key, eq, vv) == Bool.pick(Maybe<&2, V.Json>,
    Lazy.stop(Bool, eq, True{}, _u => V.has.go(rest, key)), Some{V.find.at(rest, key, eq, vv)}, None{}) :
    Maybe<&2, V.Json>}

def search_at(rest, key, eq, vv):
  match rest:
    case V.JPair{+k2, +v2, +r2}:
      match eq:
        case True{}:
          {==}
        case False{}:
          search_at(r2, key, V.find.eq(k2, key), v2)
    case V.JBind{+src, +nn, +v2, +r2}:
      match eq:
        case True{}:
          {==}
        case False{}:
          search_at(r2, key, V.span.eq(src, nn, key), v2)
    case V.JNull{}:
      match eq:
        case True{}:
          {==}
        case False{}:
          {==}
    case V.JBool{_}:
      match eq:
        case True{}:
          {==}
        case False{}:
          {==}
    case V.JNum{_}:
      match eq:
        case True{}:
          {==}
        case False{}:
          {==}
    case V.JStr{_}:
      match eq:
        case True{}:
          {==}
        case False{}:
          {==}
    case V.JArr{_}:
      match eq:
        case True{}:
          {==}
        case False{}:
          {==}
    case V.JObj{_}:
      match eq:
        case True{}:
          {==}
        case False{}:
          {==}
    case V.JNil{}:
      match eq:
        case True{}:
          {==}
        case False{}:
          {==}
    case V.JCons{_, _}:
      match eq:
        case True{}:
          {==}
        case False{}:
          {==}
    case V.JSpan{_, _}:
      match eq:
        case True{}:
          {==}
        case False{}:
          {==}

def Laws.lookup_by_has(val, key):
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
      match ps:
        case V.JPair{+k2, +v2, +r2}:
          search_at(r2, key, V.find.eq(k2, key), v2)
        case V.JBind{+src, +nn, +v2, +r2}:
          search_at(r2, key, V.span.eq(src, nn, key), v2)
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
        case V.JSpan{_, _}:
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

# the default over a picked answer is the default picked
law default_pick:
  for there: Bool
  for +got: V.Json
  for +other: V.Json
  {Maybe.default(&2, V.Json, Bool.pick(Maybe<&2, V.Json>, there, Some{got}, None{}), other) ==
    Bool.pick(V.Json, there, got, other) : V.Json}

def default_pick(there, got, other):
  match there:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.get_or_by_has(val, key, other):
  Equal.trans(V.Json, Ezjson.get_or(val, key, other),
    Maybe.default(&2, V.Json, Bool.pick(Maybe<&2, V.Json>, Ezjson.has(val, key), Some{Ezjson.get(val, key)},
      None{}), other),
    Bool.pick(V.Json, Ezjson.has(val, key), Ezjson.get(val, key), other),
    Equal.cong(Maybe<&2, V.Json>, V.Json, zz => Maybe.default(&2, V.Json, zz, other), V.lookup(val, key),
      Bool.pick(Maybe<&2, V.Json>, Ezjson.has(val, key), Some{Ezjson.get(val, key)}, None{}),
      Laws.lookup_by_has(val, key)),
    default_pick(Ezjson.has(val, key), Ezjson.get(val, key), other))

# a search that has no match reads null, from any pair on
law absent_at:
  for +rest: V.Json
  for +key: String
  for eq: Bool
  for +vv: V.Json
  {Bool.pick(V.Json, Lazy.stop(Bool, eq, True{}, _u => V.has.go(rest, key)), V.find.at(rest, key, eq, vv),
    V.null()) == V.find.at(rest, key, eq, vv) : V.Json}

def absent_at(rest, key, eq, vv):
  match rest:
    case V.JPair{+k2, +v2, +r2}:
      match eq:
        case True{}:
          {==}
        case False{}:
          absent_at(r2, key, V.find.eq(k2, key), v2)
    case V.JBind{+src, +nn, +v2, +r2}:
      match eq:
        case True{}:
          {==}
        case False{}:
          absent_at(r2, key, V.span.eq(src, nn, key), v2)
    case V.JNull{}:
      match eq:
        case True{}:
          {==}
        case False{}:
          {==}
    case V.JBool{_}:
      match eq:
        case True{}:
          {==}
        case False{}:
          {==}
    case V.JNum{_}:
      match eq:
        case True{}:
          {==}
        case False{}:
          {==}
    case V.JStr{_}:
      match eq:
        case True{}:
          {==}
        case False{}:
          {==}
    case V.JArr{_}:
      match eq:
        case True{}:
          {==}
        case False{}:
          {==}
    case V.JObj{_}:
      match eq:
        case True{}:
          {==}
        case False{}:
          {==}
    case V.JNil{}:
      match eq:
        case True{}:
          {==}
        case False{}:
          {==}
    case V.JCons{_, _}:
      match eq:
        case True{}:
          {==}
        case False{}:
          {==}
    case V.JSpan{_, _}:
      match eq:
        case True{}:
          {==}
        case False{}:
          {==}

# where has is false, get reads null
law absent_is_null:
  for +val: V.Json
  for +key: String
  {Bool.pick(V.Json, Ezjson.has(val, key), Ezjson.get(val, key), Ezjson.null()) == Ezjson.get(val, key) : V.Json}

def absent_is_null(val, key):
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
      match ps:
        case V.JPair{+k2, +v2, +r2}:
          absent_at(r2, key, V.find.eq(k2, key), v2)
        case V.JBind{+src, +nn, +v2, +r2}:
          absent_at(r2, key, V.span.eq(src, nn, key), v2)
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
        case V.JSpan{_, _}:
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

def Laws.get_is_get_or_null(val, key):
  Equal.sym(V.Json, Ezjson.get_or(val, key, Ezjson.null()), Ezjson.get(val, key),
    Equal.trans(V.Json, Ezjson.get_or(val, key, Ezjson.null()),
      Bool.pick(V.Json, Ezjson.has(val, key), Ezjson.get(val, key), Ezjson.null()), Ezjson.get(val, key),
      Laws.get_or_by_has(val, key, Ezjson.null()), absent_is_null(val, key)))

# lookup, once what has says is known
law lookup_when:
  for +val: V.Json
  for +key: String
  for +there: Bool
  for h_has: {Ezjson.has(val, key) == there : Bool}
  {V.lookup(val, key) == Bool.pick(Maybe<&2, V.Json>, there, Some{Ezjson.get(val, key)}, None{}) :
    Maybe<&2, V.Json>}

def lookup_when(val, key, there, h_has):
  Equal.trans(Maybe<&2, V.Json>, V.lookup(val, key),
    Bool.pick(Maybe<&2, V.Json>, Ezjson.has(val, key), Some{Ezjson.get(val, key)}, None{}),
    Bool.pick(Maybe<&2, V.Json>, there, Some{Ezjson.get(val, key)}, None{}),
    Laws.lookup_by_has(val, key),
    Equal.cong(Bool, Maybe<&2, V.Json>, zz => Bool.pick(Maybe<&2, V.Json>, zz, Some{Ezjson.get(val, key)}, None{}),
      Ezjson.has(val, key), there, h_has))

# get_or, once what has says is known
law get_or_when:
  for +val: V.Json
  for +key: String
  for +other: V.Json
  for +there: Bool
  for h_has: {Ezjson.has(val, key) == there : Bool}
  {Ezjson.get_or(val, key, other) == Bool.pick(V.Json, there, Ezjson.get(val, key), other) : V.Json}

def get_or_when(val, key, other, there, h_has):
  Equal.trans(V.Json, Ezjson.get_or(val, key, other),
    Bool.pick(V.Json, Ezjson.has(val, key), Ezjson.get(val, key), other),
    Bool.pick(V.Json, there, Ezjson.get(val, key), other),
    Laws.get_or_by_has(val, key, other),
    Equal.cong(Bool, V.Json, zz => Bool.pick(V.Json, zz, Ezjson.get(val, key), other), Ezjson.has(val, key), there,
      h_has))

def Laws.missing_gives_default(val, key, other, h_has):
  (lookup_when(val, key, False{}, h_has), get_or_when(val, key, other, False{}, h_has))

def Laws.null_is_kept(val, key, other, h_has, h_null):
  (Equal.trans(Maybe<&2, V.Json>, V.lookup(val, key), Some{Ezjson.get(val, key)}, Some{Ezjson.null()},
    lookup_when(val, key, True{}, h_has),
    Equal.cong(V.Json, Maybe<&2, V.Json>, zz => Some{zz}, Ezjson.get(val, key), Ezjson.null(), h_null)),
   Equal.trans(V.Json, Ezjson.get_or(val, key, other), Ezjson.get(val, key), Ezjson.null(),
    get_or_when(val, key, other, True{}, h_has), h_null))

# a first pair that has the key, once has and get are known to read it
law first_read:
  for +val: V.Json
  for +key: String
  for +vv: V.Json
  for +other: V.Json
  for +h_has: {Ezjson.has(val, key) == True{} : Bool}
  for +h_get: {Ezjson.get(val, key) == vv : V.Json}
  {V.lookup(val, key) == Some{vv} : Maybe<&2, V.Json>} & {Ezjson.get_or(val, key, other) == vv : V.Json}

def first_read(val, key, vv, other, h_has, h_get):
  (Equal.trans(Maybe<&2, V.Json>, V.lookup(val, key), Some{Ezjson.get(val, key)}, Some{vv},
    lookup_when(val, key, True{}, h_has),
    Equal.cong(V.Json, Maybe<&2, V.Json>, zz => Some{zz}, Ezjson.get(val, key), vv, h_get)),
   Equal.trans(V.Json, Ezjson.get_or(val, key, other), Ezjson.get(val, key), vv,
    get_or_when(val, key, other, True{}, h_has), h_get))

# a search whose pending pair matched reads that pair
law matched:
  for +rest: V.Json
  for +key: String
  for +vv: V.Json
  {V.find.at(rest, key, True{}, vv) == vv : V.Json}

def matched(rest, key, vv):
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

def Laws.first_pair_wins(k2, vv, rest, key, other, h_eq):
  +e_key = Equal.trans(Bool, V.find.eq(k2, key), V.find.eq(key, key), True{},
    Equal.cong(String, Bool, zz => V.find.eq(zz, key), k2, key, h_eq), M2.find_eq_refl(key))
  first_read(V.JObj{V.JPair{k2, vv, rest}}, key, vv, other,
    Equal.cong(Bool, Bool, zz => Lazy.stop(Bool, zz, True{}, _u => V.has.go(rest, key)), V.find.eq(k2, key), True{},
      e_key),
    Equal.trans(V.Json, V.find.at(rest, key, V.find.eq(k2, key), vv), V.find.at(rest, key, True{}, vv), vv,
      Equal.cong(Bool, V.Json, zz => V.find.at(rest, key, zz, vv), V.find.eq(k2, key), True{}, e_key),
      matched(rest, key, vv)))
