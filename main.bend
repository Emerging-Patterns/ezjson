# ezjson: JSON for Bend 2, with a parser, a printer and a pull cursor
#
# `parse` reads text into Maybe Json. `print` writes compact text and
# `pretty` indented text. `cursor` reads one event at a time. Build null,
# booleans, numbers, strings, arrays, and objects; read them with get, at, and
# as_bool, as_str, as_num, as_u32, as_f32; get_or and has tell a missing key
# from a null, and len a missing index; items lists an array's elements and
# members an object's names and values; set changes one member; is_arr and
# is_obj tell the containers apart.
import Base
import ./src/facts.bend as _Facts
import ./src/value.bend as Value
import ./src/read.bend as Read
import ./src/octets.bend as Octets
import ./src/print.bend as Print
import ./src/pull.bend as Pull
import ./src/fixed.bend as Fixed
import ./src/js.bend as Js

# a text as a value, or None when it is not JSON
def parse(txt: String) -> Maybe<&2, Value.Json>:
  Read.parse(txt)

# a JSON text's UTF-8 octets as a value, or None when they are not JSON: the
# first `len` of them, packed four to a word, the first in a word's low bits
def parse_octets(len: U32, words: Array<U32>) -> Maybe<&2, Value.Json>:
  Octets.parse(len, words)

# a value as compact JSON
def print(val: Value.Json) -> String:
  Print.print(val)

# a value as JSON indented two spaces a level, one element or member a line,
# with no newline at the end
def pretty(val: Value.Json) -> String:
  Print.pretty(val)

# null
def null() -> Value.Json:
  Value.null()

# a boolean
def bool(flag: Bool) -> Value.Json:
  Value.bool(flag)

# a string
def str(txt: String) -> Value.Json:
  Value.str(txt)

# a JSON number from its text, or null when that text is not one
def num(raw: String) -> Value.Json:
  Value.num(raw)

# an object from pairs
def obj(pairs: List<&1, String & Value.Json>) -> Value.Json:
  Value.obj(pairs)

# an array from a list
def arr(items: List<&2, Value.Json>) -> Value.Json:
  Value.arr(items)

# an array from a list, each element as `one` writes it: `arr_of(~String, ~str,
# names)` is an array of strings
def arr_of(~A: Data, ~one: A -> Value.Json, items: List<&2, A>) -> Value.Json:
  Value.arr_of(~A, ~one, items)

# an object's value at a key; JNull when it is not an object or has no such
# key
def get(val: Value.Json, key: String) -> Value.Json:
  Value.get(val, key)

# an object's value at a key, or `default` when it is not an object or has no
# such key. A key whose value is null gives null, not `default`
def get_or(val: Value.Json, key: String, default: Value.Json) -> Value.Json:
  Value.get_or(val, key, default)

# an array's item at an index; JNull when it is not an array or has none
def at(val: Value.Json, idx: U32) -> Value.Json:
  Value.at(val, idx)

# whether an object has a key; false when the value is not an object. Tells
# a missing key from a key whose value is null, which `get` does not; to read
# the value as well, `get_or` walks the object once
def has(val: Value.Json, key: String) -> Bool:
  Value.has(val, key)

# how many elements an array, or members an object, has; 0 for anything else
def len(val: Value.Json) -> U32:
  Value.len(val)

# an array's elements, in order; [] when the value is not an array. One
# walk of the array, where a loop over `at` walks it again for every index
def items(val: Value.Json) -> List<&2, Value.Json>:
  Value.items(val)

# an array's elements as `one` reads them, in order; none when the value is not
# an array, or when `one` reads any element as none: `as_list(~String, ~as_str,
# val)` is an array of strings and nothing else
def as_list(~A: Data, ~one: Value.Json -> Maybe<&2, A>, val: Value.Json) -> Maybe<&2, List<&2, A>>:
  Value.as_list(~A, ~one, val)

# an object's names and values, in order; none for a value that is not an
# object
def members(val: Value.Json) -> List<&2, Value.Member()>:
  Value.members(val)

# an object with `key` set to `new`: in its place, or as the last when the
# object has no such key. A value that is not an object is left as it is
def set(val: Value.Json, key: String, new: Value.Json) -> Value.Json:
  Value.set(val, key, new)

# whether a value is an array
def is_arr(val: Value.Json) -> Bool:
  Value.is_arr(val)

# whether a value is an object
def is_obj(val: Value.Json) -> Bool:
  Value.is_obj(val)

# a boolean, or none when the value is not one
def as_bool(val: Value.Json) -> Maybe<&2, Bool>:
  Value.as_bool(val)

# a string, or none when the value is not one
def as_str(val: Value.Json) -> Maybe<&2, String>:
  Value.as_str(val)

# a number's text, or none when the value is not a number
def as_num(val: Value.Json) -> Maybe<&2, String>:
  Value.as_num(val)

# a number's text written with `places` decimals, rounded half to even on
# its decimal digits (not through a binary float), as Python's `'%.Nf'`
# writes a value whose decimal text is exact; None when the text is not a
# JSON number. A `-` is kept even when the result is zero: `-0.04` to one
# place is `-0.0`
def num.fixed(raw: String, places: Nat) -> Maybe<&2, String>:
  Fixed.fixed(raw, places)

# a number's text as JavaScript writes the number (ECMA-262's
# Number::toString, which JSON.stringify and RFC 8785 follow; Go's
# encoding/json does too, but keeps the sign of `-0`): `1.50` is `1.5`, `1E5`
# is `100000`, `1e21` is `1e+21`, `0.0000001` is `1e-7` and `-0.0` is `0`. It
# works on the decimal digits, not through a binary float, so a number of more
# digits than a double holds keeps them all. None when the text is not a JSON
# number, or its exponent does not fit a U32
def num.js(raw: String) -> Maybe<&2, String>:
  Js.js(raw)

# a number as a U32, or none when it is not one or does not fit
def as_u32(val: Value.Json) -> Maybe<&2, U32>:
  Value.as_u32(val)

# a number as an F32, or none when it is not one or does not fit
def as_f32(val: Value.Json) -> Maybe<&2, F32>:
  Value.as_f32(val)

# a cursor at the start of a JSON text. It holds the unread suffix of that
# text. A span event keeps its own suffix, so it stays valid after `next`
# moves the cursor, and it is gone when the event is dropped
def cursor(src: String) -> Pull.Cur:
  Pull.cursor(src)

# the next event. Commas and colons are not events. After the root value,
# the next call is the end, or an error if another value follows
def next(cur: Pull.Cur) -> (Pull.Ev & Pull.Cur):
  Pull.next(cur)

# drop the next value, scalar or container, without building it
def skip(cur: Pull.Cur) -> Pull.Cur:
  Pull.skip(cur)

# the text of a string, key, or number event, copying a span. None otherwise
def text(ev: Pull.Ev) -> Maybe<&2, String>:
  Pull.text(ev)
