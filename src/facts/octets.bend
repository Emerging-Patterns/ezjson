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
import ./octets/fed.bend as Fed
import ./octets/plain.bend as Run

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

# --- reading leaves the words ---

# the octet that `Octets.peek` reads at a place
def octet(words: Array<U32>, at: U32) -> U32:  # noqa: L001 the laws say things with it
  Held.got(Octets.peek(words, at))

# of an array that some data says
law peek_keeps.held:
  for -words: Array<U32>
  for +at: U32
  for held: Held.Held(words)
  {(words, octet(words, at)) == Octets.peek(words, at) : Array<U32> & U32}

# the lemma of the held words
def peek_keeps.held(words, at, held):
  (tree, same) = held
  %same : {(_, octet(_, at)) == Octets.peek(_, at) : Array<U32> & U32}
  Held.peek_same(tree, at)

# LAW: reading an octet gives the words back as they were
law peek_keeps:
  for words: Array<U32>
  for +at: U32
  {(words, octet(words, at)) == Octets.peek(words, at) : Array<U32> & U32}

# some data says every array
def peek_keeps(words, at):
  peek_keeps.held(words, at, Held.is_held(words))

# --- a plain run ---

# every octet is a character of a string that stands for itself: no quote, no
# backslash, no control character, and ASCII
def Plain(octets: List<&2, U32>) -> Type:  # noqa: L001 the laws say things with it
  match octets:
    case Nil{}:
      Unit
    case Con{+octet, rest}:
      {U32.is_eq(octet, 34) == False{} : Bool} &
      {U32.is_eq(octet, 92) == False{} : Bool} &
      {U32.is_lt(octet, 32) == False{} : Bool} &
      {U32.is_lt(octet, 128) == True{} : Bool} &
      Plain(rest)

# when an octet is left where a run ended, it is the one the run gives
def Stop(rest: Nat, -words: Array<U32>, stop: U32, octet_there: U32) -> Type:  # noqa: L001 the laws say things with it
  match rest:
    case 0n:
      Unit
    case 1n+_:
      {octet_there == octet(words, stop) : U32}

# what is so of a run over a string from a place, by where it ended: the words
# are as they were; `count` octets were passed over and `rest` are left of
# `left`; those from the place are the ones passed over, then those from where
# it ended; the ones passed over are plain, and their copy is their text
def Passed(-words: Array<U32>, +left: Nat, +at: U32, ran: Octets.Ran) -> Type:  # noqa: L001 the laws say things with it
  match ran:
    case Octets.Ran{after, +rest, +stop, +count, +octet_there}:
      {words == after : Array<U32>} &
      {Nat.add(count, rest) == left : Nat} &
      {Octets.octets.go(left, Octets.peek(words, at), at) ==
        List.append(&2, U32, Octets.octets.go(count, Octets.peek(words, at), at),
          Octets.octets.go(rest, Octets.peek(words, stop), stop)) : List<&2, U32>} &
      Plain(Octets.octets.go(count, Octets.peek(words, at), at)) &
      {Octets.copy(count, words, stop) == (words, Utf8.text(Octets.octets.go(count, Octets.peek(words, at), at))) :
        Array<U32> & String} &
      Stop(rest, words, stop, octet_there)

# one plain octet before plain ones
law plain_one:
  for +octet: U32
  for +rest: List<&2, U32>
  for facts: {U32.is_eq(octet, 34) == False{} : Bool} & {U32.is_eq(octet, 92) == False{} : Bool} &
    {U32.is_lt(octet, 32) == False{} : Bool} & {U32.is_lt(octet, 128) == True{} : Bool} &
    {Run.all(rest) == True{} : Bool}
  for ih: {Run.all(rest) == True{} : Bool} -> Plain(rest)
  Plain(octet <> rest)

# the four tests, then the rest
def plain_one(octet, rest, facts, ih):
  (quote, f1) = facts
  (back, f2) = f1
  (ctrl, f3) = f2
  (ascii, others) = f3
  (quote, (back, (ctrl, (ascii, ih(others)))))

# a list the lemmas found plain is plain
law plain_each:
  for octets: List<&2, U32>
  for +e: {Run.all(octets) == True{} : Bool}
  Plain(octets)

# octet by octet
def plain_each(octets, e):
  match octets:
    case Nil{}:
      Unit{}
    case Con{+octet, +rest}:
      plain_one(octet, rest, Run.split(U32.is_eq(octet, 34), U32.is_eq(octet, 92), U32.is_lt(octet, 32),
        U32.is_lt(octet, 128), Run.all(rest), e), others => plain_each(rest, others))

# plain octets are their characters
law plain_text:
  for count: Nat
  for +tree: Held.Tree
  for +at: U32
  for plain: Plain(Held.octets(tree, count, at))
  {Run.chars(tree, count, at) == Utf8.text(Held.octets(tree, count, at)) : String}

# one ASCII octet after another
def plain_text(count, tree, at, plain):
  match count:
    case 0n:
      {==}
    case 1n+(+count):
      (_, plain) = plain
      (_, plain) = plain
      (_, plain) = plain
      (ascii, others) = plain
      %Equal.sym(String, Utf8.text(Held.octet(tree, at) <> Held.octets(tree, count, U32.add(at, 1))),
        SCon{Chr{Held.octet(tree, at)}, Utf8.text(Held.octets(tree, count, U32.add(at, 1)))},
        text_ascii(Held.octet(tree, at), Held.octets(tree, count, U32.add(at, 1)),
          Equal.sym(Bool, U32.is_lt(Held.octet(tree, at), 128), True{}, ascii))) :
        {SCon{Chr{Held.octet(tree, at)}, Run.chars(tree, count, U32.add(at, 1))} == _ : String}
      Equal.cong(String, String, s => SCon{Chr{Held.octet(tree, at)}, s}, Run.chars(tree, count, U32.add(at, 1)),
        Utf8.text(Held.octets(tree, count, U32.add(at, 1))), plain_text(count, tree, U32.add(at, 1), others))

# the octets of the held words, as `Octets.octets.go` has them
law held_octets:
  for +tree: Held.Tree
  for +count: Nat
  for +at: U32
  {Held.octets(tree, count, at) == Octets.octets.go(count, Octets.peek(Held.held(tree), at), at) : List<&2, U32>}

# by the lemma, from the octet read
def held_octets(tree, count, at):
  %Held.peek_same(tree, at) : {Held.octets(tree, count, at) == Octets.octets.go(count, _, at) : List<&2, U32>}
  Held.octets_same.go(tree, count, at)

# the lemmas' stop is this one
law stop_same:
  for rest: Nat
  for +tree: Held.Tree
  for +stop: U32
  for +octet_there: U32
  for ends: Run.Stop(rest, tree, stop, octet_there)
  Stop(rest, Held.held(tree), stop, octet_there)

# the same on each side
def stop_same(rest, tree, stop, octet_there, ends):
  match rest:
    case 0n:
      Unit{}
    case 1n+_:
      ends

# the lemmas' account of a run, as `Passed` says it
law passed.held:
  for +tree: Held.Tree
  for +left: Nat
  for +at: U32
  for ran: Octets.Ran
  for fact: Run.Ended(tree, left, at, 0n, ran)
  Passed(Held.held(tree), left, at, ran)

# part by part
def passed.held(tree, left, at, ran, fact):
  match ran:
    case Octets.Ran{after, +rest, +stop, +count, +octet_there}:
      (more, facts) = fact
      (e_count, f1) = facts
      (e_after, f2) = f1
      (e_left, f3) = f2
      (e_stop, f4) = f3
      (split, f5) = f4
      (all, ends) = f5
      +more = more
      +same = {Equal.trans(Nat, more, Nat.add(more, 0n), count,
        Equal.sym(Nat, Nat.add(more, 0n), more, Run.add_none(more)), e_count) : {more == count : Nat}}
      +all = {%same : {Run.all(Held.octets(tree, _, at)) == True{} : Bool}
        all : {Run.all(Held.octets(tree, count, at)) == True{} : Bool}}
      (e_after,
        (%same : {Nat.add(_, rest) == left : Nat}
          e_left,
        (%held_octets(tree, left, at) :
          {_ == List.append(&2, U32, Octets.octets.go(count, Octets.peek(Held.held(tree), at), at),
            Octets.octets.go(rest, Octets.peek(Held.held(tree), stop), stop)) : List<&2, U32>}
          %held_octets(tree, count, at) :
            {Held.octets(tree, left, at) ==
              List.append(&2, U32, _, Octets.octets.go(rest, Octets.peek(Held.held(tree), stop), stop)) :
              List<&2, U32>}
          %held_octets(tree, rest, stop) :
            {Held.octets(tree, left, at) == List.append(&2, U32, Held.octets(tree, count, at), _) : List<&2, U32>}
          %same :
            {Held.octets(tree, left, at) ==
              List.append(&2, U32, Held.octets(tree, _, at), Held.octets(tree, rest, stop)) : List<&2, U32>}
          split,
        (%held_octets(tree, count, at) : Plain(_)
          plain_each(Held.octets(tree, count, at), all),
        (%held_octets(tree, count, at) :
          {Octets.copy(count, Held.held(tree), stop) == (Held.held(tree), Utf8.text(_)) : Array<U32> & String}
          %plain_text(count, tree, at, plain_each(Held.octets(tree, count, at), all)) :
            {Octets.copy(count, Held.held(tree), stop) == (Held.held(tree), _) : Array<U32> & String}
          %e_stop :
            {Octets.copy(count, Held.held(tree), _) == (Held.held(tree), Run.chars(tree, count, at)) :
              Array<U32> & String}
          %same :
            {Octets.copy(count, Held.held(tree), Run.on(more, at)) ==
              (Held.held(tree), Run.chars(tree, count, at)) : Array<U32> & String}
          %same :
            {Octets.copy(_, Held.held(tree), Run.on(more, at)) ==
              (Held.held(tree), Run.chars(tree, _, at)) : Array<U32> & String}
          Equal.sym(Array<U32> & String, (Held.held(tree), Run.chars(tree, more, at)),
            Octets.copy(more, Held.held(tree), Run.on(more, at)), Run.copied(tree, more, at)),
        stop_same(rest, tree, stop, octet_there, ends))))))

# of an array that some data says
law run_plain.held:
  for +left: Nat
  for -words: Array<U32>
  for +at: U32
  for held: Held.Held(words)
  Passed(words, left, at, Octets.run.str(left, Octets.mark.str(Octets.peek(words, at)), at, 0n))

# the lemmas on the held words
def run_plain.held(left, words, at, held):
  (tree, same) = held
  +tree = tree
  %same : Passed(_, left, at, Octets.run.str(left, Octets.mark.str(Octets.peek(_, at)), at, 0n))
  %Held.peek_same(tree, at) : Passed(Held.held(tree), left, at, Octets.run.str(left, Octets.mark.str(_), at, 0n))
  passed.held(tree, left, at,
    Octets.run.str(left, Octets.mark.str((Held.held(tree), Held.octet(tree, at))), at, 0n),
    Run.ends(left, tree, at, 0n))

# LAW: a run over a string passes plain characters, which are what is copied
law run_plain:
  for +left: Nat
  for words: Array<U32>
  for +at: U32
  Passed(words, left, at, Octets.run.str(left, Octets.mark.str(Octets.peek(words, at)), at, 0n))

# some data says every array
def run_plain(left, words, at):
  run_plain.held(left, words, at, Held.is_held(words))

# --- appended text ---

# LAW: after one text, a run goes on with the next from the state that is left
law run_append:
  for a: String
  for -b: String
  for +rd: Read.Read
  {Read.run(a ++ b, rd) == Read.run(b, Octets.feed(a, rd)) : Maybe<&2, V.Json>}

# the lemma of characters fed first
def run_append(a, b, rd):
  Equal.sym(Maybe<&2, V.Json>, Read.run(b, Octets.feed(a, rd)), Read.run(a ++ b, rd), Fed.run_feed(a, b, rd))

# --- one step of the decoder ---

# LAW: a step's characters stand before the text of the octets after it
law text_step:
  for +octet: U32
  for +rest: List<&2, U32>
  for +st: Utf8.Utf
  for +chars: String
  for +next: Utf8.Utf
  for e: {Utf8.step(st, octet) == Utf8.Step{chars, next} : Utf8.Step}
  {Utf8.text.go(octet <> rest, st) == chars ++ Utf8.text.go(rest, next) : String}

# by what the step is
def text_step(octet, rest, st, chars, next, e):
  %Equal.sym(Utf8.Step, Utf8.step(st, octet), Utf8.Step{chars, next}, e) :
    {Utf8.text.on(_, s => Utf8.text.go(rest, s)) == chars ++ Utf8.text.go(rest, next) : String}
  {==}
