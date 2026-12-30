# src/facts/octets: how `parse_octets` and `parse` read, for a proof outside
# this package to import. Those marked `LAW:` are guarantees, like the ones
# under laws/; the rest, and everything under octets/ and words.bend, are
# their lemmas, which may change in any release.
import Base
import ../../main.bend as Ezjson
import ../value.bend as V
import ../read.bend as Read
import ../octets.bend as Octets
import ../utf8.bend as Utf8
import ./octets/held.bend as Held
import ./octets/follow.bend as Follow

# --- octets against text ---

# of an array that some data says
law octets_read.held:
  for +len: U32
  for -words: Array<U32>
  for held: Held.Held(words)
  {Ezjson.parse_octets(len, words) == Ezjson.parse(Utf8.text(Octets.octets(len, words))) : Maybe<&2, V.Json>}

# the reader on the held words is the reader on their text
def octets_read.held(len, words, held):
  (tree, same) = held
  %same :
    {Ezjson.parse_octets(len, _) == Ezjson.parse(Utf8.text(Octets.octets(len, _))) : Maybe<&2, V.Json>}
  Follow.parse_same(tree, len)

# LAW: octets are read as their text is
law octets_read:
  for +len: U32
  for words: Array<U32>
  {Ezjson.parse_octets(len, words) == Ezjson.parse(Utf8.text(Octets.octets(len, words))) : Maybe<&2, V.Json>}

# some data says every array
def octets_read(len, words):
  octets_read.held(len, words, Held.is_held(words))

# --- a text, one character at a time ---

# LAW: parse is the reader run over the text, from its start
law parse_runs:
  for txt: String
  {Ezjson.parse(txt) == Read.run(txt, Read.idle(Read.Start{}, [])) : Maybe<&2, V.Json>}

# by what parse is
def parse_runs(_txt):
  {==}

# LAW: the reader is fed a character, and runs over the rest
law run_next:
  for ch: Char
  for rest: String
  for rd: Read.Read
  {Read.run(SCon{ch, rest}, rd) == Read.run(rest, Read.feed(ch, rd)) : Maybe<&2, V.Json>}

# by what a run is
def run_next(_ch, _rest, _rd):
  {==}

# LAW: at the end of a text the value is what the state finishes as
law run_end:
  for rd: Read.Read
  {Read.run("", rd) == Read.finish.word(rd) : Maybe<&2, V.Json>}

# by what a run is
def run_end(_rd):
  {==}

# --- ASCII ---

# LAW: an octet under 128 is its character, before the text of those after it
law text_ascii:
  for +octet: U32
  for rest: List<&2, U32>
  for low: {True{} == U32.is_lt(octet, 128) : Bool}
  {Utf8.text(octet <> rest) == SCon{Chr{octet}, Utf8.text(rest)} : String}

# it opens no sequence, so the decoder is between characters again
def text_ascii(octet, rest, low):
  %low : {Utf8.text.on(Utf8.step.lead(octet, Utf8.lead.ascii(octet, _)), st => Utf8.text.go(rest, st))
    == SCon{Chr{octet}, Utf8.text(rest)} : String}
  {==}

# --- the octets, place by place ---

# LAW: an octet is its word's, and reading it leaves the words as they are
law octet_at:
  for words: Array<U32>
  for +at: U32
  for +word: U32
  for e: {(words, word) == Array.get(U32, words, U32.shrn(at, 2n)) : Array<U32> & U32}
  {Octets.peek(words, at) == (words, U32.and(U32.shrn(word, U32.to_nat(U32.mul(U32.and(at, 3), 8))), 255)) :
    Array<U32> & U32}

# by the word read
def octet_at(words, at, word, e):
  %e :
    {Octets.peek.of(Octets.shift(at), _) == (words, U32.and(U32.shrn(word, Octets.shift(at)), 255)) :
      Array<U32> & U32}
  {==}

# LAW: the octets are those from the first place on, one place after another
law octets_from:
  for len: U32
  for words: Array<U32>
  {Octets.octets(len, words) == Octets.octets.go(U32.to_nat(len), Octets.peek(words, 0), 0) : List<&2, U32>}

# by what the octets are
def octets_from(_len, _words):
  {==}

# LAW: as many as the length says: none when none are left
law octets_none:
  for got: Array<U32> & U32
  for +at: U32
  {Octets.octets.go(0n, got, at) == [] : List<&2, U32>}

# by the pair read
def octets_none(got, _at):
  match got:
    case Tuple{_, _}:
      {==}

# LAW: and otherwise the one at this place, before those from the next on
law octets_next:
  for left: Nat
  for words: Array<U32>
  for octet: U32
  for +at: U32
  {Octets.octets.go(1n+left, (words, octet), at)
    == octet <> Octets.octets.go(left, Octets.peek(words, U32.add(at, 1)), U32.add(at, 1)) : List<&2, U32>}

# by the step
def octets_next(_left, _words, _octet, _at):
  {==}
