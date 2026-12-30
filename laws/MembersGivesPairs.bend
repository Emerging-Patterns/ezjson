# `members(obj(ps))` is `ps`; for every well-formed object `j`,
# `obj(members(j))` is `same` as `j`: `members` gives an object's names, as
# the characters they decode to, and its values, in order, a repeated name as
# often as it is there; `members(j)` is `[]` for every `j` that is not an
# object
import Base
import ../src/value.bend as V
import ../main.bend as Ezjson
import ./defs/CursorAndNumberRules.bend as D2
import ./defs/Members.bend as D3
import ./defs/ObjectTest.bend as D1

# LAW: members of an object built from pairs are those pairs
law members_obj:
  for +ms: List<&2, V.Member()>
  {Ezjson.members(Ezjson.obj(D3.pairs(ms))) == ms : List<&2, V.Member()>}

# LAW: a well-formed object is the object built from its members
law members_back:
  for +val: V.Json
  for +h_wf: {V.wf(val) == True{} : Bool}
  for h_obj: {D1.is_obj(val) == True{} : Bool}
  {D2.own(Ezjson.obj(D3.pairs(Ezjson.members(val)))) == D2.own(val) : V.Json}

# LAW: a value that is not an object has no members
law members_not_obj:
  for +val: V.Json
  for h_kind: {D1.is_obj(val) == False{} : Bool}
  {Ezjson.members(val) == [] : List<&2, V.Member()>}
