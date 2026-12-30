# `get_or(j, k, d)` is `get(j, k)` when `has(j, k)`, and `d` when not: a
# missing key, or a value that is not an object, gives the default, while a
# null value is kept and not replaced by it. Of a repeated key it reads the
# first value, as `get` does, and `get(j, k)` is `get_or(j, k, null())`.
#
# `get_or` is the default over `lookup`, which is internal, not interface:
# `lookup(j, k)` of `src/value.bend` is `Some` of `get(j, k)` when `has(j, k)`,
# and `None` when not
import Base
import ../src/value.bend as V
import ../main.bend as Ezjson

# LAW: lookup is what get reads when has says the key is there, else none
law lookup_by_has:
  for +val: V.Json
  for +key: String
  {V.lookup(val, key) ==
    Bool.pick(Maybe<&2, V.Json>, Ezjson.has(val, key), Some{Ezjson.get(val, key)}, None{}) : Maybe<&2, V.Json>}

# LAW: get_or is what get reads when has says the key is there, else the default
law get_or_by_has:
  for +val: V.Json
  for +key: String
  for +other: V.Json
  {Ezjson.get_or(val, key, other) == Bool.pick(V.Json, Ezjson.has(val, key), Ezjson.get(val, key), other) : V.Json}

# LAW: get is get_or with null as the default
law get_is_get_or_null:
  for +val: V.Json
  for +key: String
  {Ezjson.get(val, key) == Ezjson.get_or(val, key, Ezjson.null()) : V.Json}

# LAW: a missing key is none, and gives the default
law missing_gives_default:
  for +val: V.Json
  for +key: String
  for +other: V.Json
  for +h_has: {Ezjson.has(val, key) == False{} : Bool}
  {V.lookup(val, key) == None{} : Maybe<&2, V.Json>} & {Ezjson.get_or(val, key, other) == other : V.Json}

# LAW: a key whose value is null is some null, and gives null, not the default
law null_is_kept:
  for +val: V.Json
  for +key: String
  for +other: V.Json
  for +h_has: {Ezjson.has(val, key) == True{} : Bool}
  for +h_null: {Ezjson.get(val, key) == Ezjson.null() : V.Json}
  {V.lookup(val, key) == Some{Ezjson.null()} : Maybe<&2, V.Json>} &
    {Ezjson.get_or(val, key, other) == Ezjson.null() : V.Json}

# LAW: the first pair of a key is the one read, whatever pairs follow it
law first_pair_wins:
  for +k2: String
  for +vv: V.Json
  for +rest: V.Json
  for +key: String
  for +other: V.Json
  for +h_eq: {k2 == key : String}
  {V.lookup(V.JObj{V.JPair{k2, vv, rest}}, key) == Some{vv} : Maybe<&2, V.Json>} &
    {Ezjson.get_or(V.JObj{V.JPair{k2, vv, rest}}, key, other) == vv : V.Json}
