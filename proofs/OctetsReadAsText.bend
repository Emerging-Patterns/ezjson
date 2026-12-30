# proofs of laws/OctetsReadAsText.bend
import Base
import ../src/value.bend as Value
import ../src/octets.bend as Octets
import ../src/utf8.bend as Utf8
import ../main.bend as Ezjson
import ../laws/OctetsReadAsText.bend as Laws
import ./lemmas/HeldWords.bend as M1
import ./lemmas/OctetsFollowText.bend as M2

# of an array that some data says
law octets_read.held:
  for +len: U32
  for -words: Array<U32>
  for held: M1.Held(words)
  {Ezjson.parse_octets(len, words) == Ezjson.parse(Utf8.text(Octets.octets(len, words))) : Maybe<&2, Value.Json>}

def octets_read.held(len, words, held):
  (tree, same) = held
  %same :
    {Ezjson.parse_octets(len, _) == Ezjson.parse(Utf8.text(Octets.octets(len, _))) : Maybe<&2, Value.Json>}
  M2.parse_same(tree, len)

def Laws.octets_read(len, words):
  octets_read.held(len, words, M1.is_held(words))

def Laws.octet_at(words, at, word, e):
  %e :
    {Octets.peek.of(Octets.shift(at), _) == (words, U32.and(U32.shrn(word, Octets.shift(at)), 255)) :
      Array<U32> & U32}
  {==}

def Laws.octets_from(_len, _words):
  {==}

def Laws.octets_none(got, _at):
  match got:
    case Tuple{_, _}:
      {==}

def Laws.octets_next(_left, _words, _octet, _at):
  {==}
