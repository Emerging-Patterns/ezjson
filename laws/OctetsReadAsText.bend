# For every array and every length, `parse_octets` gives what `parse` gives on
# the text of the octets: their UTF-8 decoding, in which what is no UTF-8 is
# U+FFFD (laws/OctetsDecodeAsUtf8.bend). So the same texts are JSON to both,
# and with the same value. Octet `at` is the word `at / 4`'s, `at % 4` octets
# up from its low bits.
import Base
import ../src/value.bend as Value
import ../src/octets.bend as Octets
import ../src/utf8.bend as Utf8
import ../main.bend as Ezjson

# LAW: octets are read as their text is
law octets_read:
  for +len: U32
  for words: Array<U32>
  {Ezjson.parse_octets(len, words) == Ezjson.parse(Utf8.text(Octets.octets(len, words))) : Maybe<&2, Value.Json>}

# LAW: an octet is its word's, and reading it leaves the words as they are
law octet_at:
  for words: Array<U32>
  for +at: U32
  for +word: U32
  for e: {(words, word) == Array.get(U32, words, U32.shrn(at, 2n)) : Array<U32> & U32}
  {Octets.peek(words, at) == (words, U32.and(U32.shrn(word, U32.to_nat(U32.mul(U32.and(at, 3), 8))), 255)) :
    Array<U32> & U32}

# LAW: the octets are those from the first place on, one place after another
law octets_from:
  for len: U32
  for words: Array<U32>
  {Octets.octets(len, words) == Octets.octets.go(U32.to_nat(len), Octets.peek(words, 0), 0) : List<&2, U32>}

# LAW: as many as the length says: none when none are left
law octets_none:
  for got: Array<U32> & U32
  for +at: U32
  {Octets.octets.go(0n, got, at) == [] : List<&2, U32>}

# LAW: and otherwise the one at this place, before those from the next on
law octets_next:
  for left: Nat
  for words: Array<U32>
  for octet: U32
  for +at: U32
  {Octets.octets.go(1n+left, (words, octet), at)
    == octet <> Octets.octets.go(left, Octets.peek(words, U32.add(at, 1)), U32.add(at, 1)) : List<&2, U32>}
