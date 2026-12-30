# src/octets: the octets of a JSON text as a value, with no text made of them
# first. The octets are packed four to a word, the first in a word's low bits.
#
# src/read.bend says what a character does; this says it of runs of octets: a
# string without escapes and a word are found by their ends and copied out at
# once. All else goes to the reader character by character
# (laws/OctetsReadAsText.bend).
import Base
import ./value.bend as V
import ./lex.bend as Lex
import ./parse.bend as Parse
import ./read.bend as Read
import ./utf8.bend as Utf8

# --- packed octets ---

# how far an octet is up in its word
def shift(+at: U32) -> Nat:
  U32.to_nat(U32.mul(U32.and(at, 3), 8))

# an octet of a word
def peek.of(up: Nat, got: Array<U32> & U32) -> Array<U32> & U32:
  (words, word) = got
  (words, U32.and(U32.shrn(word, up), 255))

# the octet at a place
def peek(words: Array<U32>, +at: U32) -> Array<U32> & U32:
  peek.of(shift(at), Array.get(U32, words, U32.shrn(at, 2n)))

# the octets from a place on, of which the first is read
def octets.go(left: Nat, got: Array<U32> & U32, +at: U32) -> List<&2, U32>:
  match left got:
    case 0n _:
      []
    case 1n+left Tuple{words, octet}:
      octet <> octets.go(left, peek(words, U32.add(at, 1)), U32.add(at, 1))

# the first `len` octets
def octets(len: U32, words: Array<U32>) -> List<&2, U32>:
  octets.go(U32.to_nat(len), peek(words, 0), 0)

# --- runs ---

# an octet that is read, and whether its run goes on with it
type Mark is Type:
  Mark{words: Array<U32>, octet: U32, on: Bool}

# where a run ended: the octets left, the place, how many there were, and the
# octet there
type Ran is Type:
  Ran{words: Array<U32>, left: Nat, at: U32, count: Nat, octet: U32}

# whether an octet is a character of a string that stands for itself, given
# whether it is a quote, a backslash, a control character and ASCII
def plain(quote: Bool, back: Bool, ctrl: Bool, ascii: Bool) -> Bool:
  match quote back ctrl ascii:
    case False{} False{} False{} True{}:
      True{}
    case _ _ _ _:
      False{}

def mark.str(got: Array<U32> & U32) -> Mark:
  (words, +octet) = got
  Mark{words, octet, plain(U32.is_eq(octet, 34), U32.is_eq(octet, 92), U32.is_lt(octet, 32), U32.is_lt(octet, 128))}

# the octets of a string that stand for themselves
def run.str(left: Nat, mark: Mark, +at: U32, count: Nat) -> Ran:
  match left mark:
    case 0n Mark{words, _, _}:
      Ran{words, 0n, at, count, 0}
    case 1n+left Mark{words, octet, False{}}:
      Ran{words, 1n+left, at, count, octet}
    case 1n+left Mark{words, _, True{}}:
      run.str(left, mark.str(peek(words, U32.add(at, 1))), U32.add(at, 1), 1n+count)

# whether an octet is a character of a word, given what it is and whether it
# is ASCII
def wordy(cls: Lex.Class, ascii: Bool) -> Bool:
  match cls ascii:
    case Lex.COther{} True{}:
      True{}
    case _ _:
      False{}

def mark.word(got: Array<U32> & U32) -> Mark:
  (words, +octet) = got
  Mark{words, octet, wordy(Read.kind(octet), U32.is_lt(octet, 128))}

# the octets of a word
def run.word(left: Nat, mark: Mark, +at: U32, count: Nat) -> Ran:
  match left mark:
    case 0n Mark{words, _, _}:
      Ran{words, 0n, at, count, 0}
    case 1n+left Mark{words, octet, False{}}:
      Ran{words, 1n+left, at, count, octet}
    case 1n+left Mark{words, _, True{}}:
      run.word(left, mark.word(peek(words, U32.add(at, 1))), U32.add(at, 1), 1n+count)

# ASCII octets as text, from the last to the first, in front of what is there
def copy.go(count: Nat, got: Array<U32> & U32, +at: U32, out: String) -> Array<U32> & String:
  match count got:
    case 0n Tuple{words, _}:
      (words, out)
    case 1n+count Tuple{words, octet}:
      copy.go(count, peek(words, U32.sub(at, 1)), U32.sub(at, 1), SCon{Chr{octet}, out})

# the `count` ASCII octets before a place, as text
def copy(count: Nat, words: Array<U32>, +at: U32) -> Array<U32> & String:
  copy.go(count, peek(words, U32.sub(at, 1)), U32.sub(at, 1), "")

# a text onto characters kept last first
def onto(txt: String, buf: List<&2, Char>) -> List<&2, Char>:
  match txt:
    case SNil{}:
      buf
    case SCon{ch, txt}:
      onto(txt, ch <> buf)

# --- the reader ---

# where the reading stands: the octets left, the place of the next, and the
# decoder's and the reader's state there
type Here is Type:
  Here{words: Array<U32>, left: Nat, at: U32, utf: Utf8.Utf, rd: Read.Read}

# every character of a text, in order
def feed(txt: String, rd: Read.Read) -> Read.Read:
  match txt:
    case SNil{}:
      rd
    case SCon{ch, txt}:
      feed(txt, Read.feed(ch, rd))

# the characters an octet gives, once it is decoded
def one.fed(st: Utf8.Step, words: Array<U32>, left: Nat, at: U32, rd: Read.Read) -> Here:
  match st:
    case Utf8.Step{chars, utf}:
      Here{words, left, at, utf, feed(chars, rd)}

# one octet
def one(got: Array<U32> & U32, left: Nat, at: U32, utf: Utf8.Utf, rd: Read.Read) -> Here:
  (words, octet) = got
  one.fed(Utf8.step(utf, octet), words, left, U32.add(at, 1), rd)

# a run in a string is copied: the string itself, when it is all of it, else
# more of its characters, and then the octet that ended the run
def str.at(
  quote: Bool,
  got: Array<U32> & String,
  left: Nat,
  +at: U32,
  octet: U32,
  buf: List<&2, Char>,
  top: Read.Top,
  more: List<&2, Parse.Frame>
) -> Here:
  match quote got buf:
    case True{} Tuple{words, txt} Nil{}:
      Here{words, left, U32.add(at, 1), Utf8.Whole{}, Read.put.str(txt, top, more)}
    case _ Tuple{words, txt} buf:
      one((words, octet), left, at, Utf8.Whole{}, Read.Read{Lex.Str{}, onto(txt, buf), top, more})

# in a string, after a run of octets that stand for themselves
def str(ran: Ran, buf: List<&2, Char>, top: Read.Top, more: List<&2, Parse.Frame>) -> Here:
  match ran:
    case Ran{words, 0n, at, _, _}:
      Here{words, 0n, at, Utf8.Whole{}, Read.Read{Lex.Str{}, buf, top, more}}
    case Ran{words, 1n+left, +at, count, +octet}:
      str.at(U32.is_eq(octet, 34), copy(count, words, at), left, at, octet, buf, top, more)

# a run of a word is copied: the word itself, when an ASCII octet ended it
def word.at(
  ascii: Bool,
  got: Array<U32> & String,
  left: Nat,
  at: U32,
  top: Read.Top,
  more: List<&2, Parse.Frame>
) -> Here:
  match ascii got:
    case True{} Tuple{words, txt}:
      Here{words, left, at, Utf8.Whole{}, Read.put.word(Read.word(txt), top, more)}
    case False{} Tuple{words, txt}:
      Here{words, left, at, Utf8.Whole{}, Read.Read{Lex.Word{}, onto(txt, []), top, more}}

# after the octets of a word
def word(ran: Ran, top: Read.Top, more: List<&2, Parse.Frame>) -> Here:
  match ran:
    case Ran{words, left, +at, count, octet}:
      word.at(U32.is_lt(octet, 128), copy(count, words, at), left, at, top, more)

# an octet between tokens, given whether it is ASCII and what it is
def between(
  ascii: Bool,
  cls: Lex.Class,
  words: Array<U32>,
  octet: U32,
  left: Nat,
  +at: U32,
  top: Read.Top,
  more: List<&2, Parse.Frame>
) -> Here:
  match ascii cls:
    case False{} _:
      one((words, octet), left, at, Utf8.Whole{}, Read.idle(top, more))
    case True{} Lex.COther{}:
      word(run.word(left, mark.word(peek(words, U32.add(at, 1))), U32.add(at, 1), 1n), top, more)
    case True{} cls:
      Here{words, left, U32.add(at, 1), Utf8.Whole{}, Read.between(cls, Chr{octet}, top, more)}

# from between tokens
def idle(got: Array<U32> & U32, left: Nat, at: U32, top: Read.Top, more: List<&2, Parse.Frame>) -> Here:
  (words, +octet) = got
  between(U32.is_lt(octet, 128), Read.kind(octet), words, octet, left, at, top, more)

# the octets left, each token at once where it can be; `fuel` is more than
# there are
def run(fuel: Nat, here: Here) -> Maybe<&2, V.Json>:
  match fuel here:
    case 0n _:
      None{}
    case 1n+_ Here{_, _, _, _, Read.Read{Lex.Bad{}, _, _, _}}:
      None{}
    case 1n+_ Here{_, 0n, _, utf, rd}:
      Read.finish.word(feed(Utf8.end(utf), rd))
    case 1n+fuel Here{words, 1n+left, +at, Utf8.Whole{}, Read.Read{Lex.Idle{}, _, top, more}}:
      run(fuel, idle(peek(words, at), left, at, top, more))
    case 1n+fuel Here{words, 1n+left, +at, Utf8.Whole{}, Read.Read{Lex.Str{}, buf, top, more}}:
      run(fuel, str(run.str(1n+left, mark.str(peek(words, at)), at, 0n), buf, top, more))
    case 1n+fuel Here{words, 1n+left, +at, utf, rd}:
      run(fuel, one(peek(words, at), left, at, utf, rd))

# the first `len` octets as a value, or none when they are no JSON
def parse(len: U32, words: Array<U32>) -> Maybe<&2, V.Json>:
  +left = U32.to_nat(len)
  run(1n+left, Here{words, left, 0, Utf8.Whole{}, Read.idle(Read.Start{}, [])})
