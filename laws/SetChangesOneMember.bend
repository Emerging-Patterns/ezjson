# For every object `j`, `get(set(j, k, v), k)` is `v`, and every other name
# reads as it does in `j`. The names of `set(j, k, v)` are those of `j` in
# their order, with `k` after them when `j` has no `k`: a member is changed in
# its place, and a new one is the last. Of a repeated name the first is
# changed, the one `get` reads. `set` of a well-formed value into a
# well-formed one is well-formed, and `set(j, k, v)` is `j` for every `j` that
# is not an object
import Base
import ../src/value.bend as V
import ../main.bend as Ezjson
import ./defs/Members.bend as D2
import ./defs/ObjectTest.bend as D1

# LAW: the name that was set reads as the new value
law set_get:
  for +val: V.Json
  for +key: String
  for +new: V.Json
  for h_obj: {D1.is_obj(val) == True{} : Bool}
  {Ezjson.get(Ezjson.set(val, key, new), key) == new : V.Json}

# LAW: every other name reads as before
law set_get_other:
  for +val: V.Json
  for +key: String
  for +new: V.Json
  for +other: String
  for h_ne: {key != other : String}
  {Ezjson.get(Ezjson.set(val, key, new), other) == Ezjson.get(val, other) : V.Json}

# the names with `key` after them unless it is there
def with(there: Bool, names: List<&2, String>, key: String) -> List<&2, String>:
  match there:
    case True{}:
      names
    case False{}:
      List.append(&2, String, names, [key])

# LAW: the names stay in their order, and a new one is the last
law set_names:
  for +val: V.Json
  for +key: String
  for +new: V.Json
  for h_obj: {D1.is_obj(val) == True{} : Bool}
  {D2.names(Ezjson.members(Ezjson.set(val, key, new))) ==
    with(Ezjson.has(val, key), D2.names(Ezjson.members(val)), key) : List<&2, String>}

# LAW: what set gives is well-formed when what it was given is
law set_wf:
  for +val: V.Json
  for +key: String
  for +new: V.Json
  for +h_wf: {V.wf(val) == True{} : Bool}
  for +h_new: {V.wf(new) == True{} : Bool}
  {V.wf(Ezjson.set(val, key, new)) == True{} : Bool}

# LAW: a value that is not an object is left as it is
law set_not_obj:
  for +val: V.Json
  for key: String
  for new: V.Json
  for h_kind: {D1.is_obj(val) == False{} : Bool}
  {Ezjson.set(val, key, new) == val : V.Json}
