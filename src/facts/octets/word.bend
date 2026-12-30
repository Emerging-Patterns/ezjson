# the octet reader in a word: its octets at once
import Base
import ../../value.bend as V
import ../../lex.bend as Lex
import ../../parse.bend as Parse
import ../../read.bend as Read
import ../../utf8.bend as Utf8
import ../../octets.bend as Octets
import ../../facts.bend as Facts
import ./held.bend as M3
import ./fed.bend as M4
import ./str.bend as M5

# a word that is open, with these characters
def open(  # noqa: L001
  buf: List<&2, Char>,
  top: Read.Top,
  more: List<&2, Parse.Frame>
) -> Read.Read:
  Read.Read{Lex.Word{}, buf, top, more}

# a word in its place
def placed(  # noqa: L001
  buf: List<&2, Char>,
  top: Read.Top,
  more: List<&2, Parse.Frame>
) -> Read.Read:
  Read.put.word(Read.word(Lex.text(buf)), top, more)

# after a value the reader is between tokens, or the text is rejected: the
# next character is read as one that ended a word is, and so is the end
law put_done:
  for +octet: U32
  for +val: V.Json
  for +top: Read.Top
  for +more: List<&2, Parse.Frame>
  ({Read.feed(Chr{octet}, Read.put(val, top, more)) ==
    Read.after(Read.kind(octet), Chr{octet}, Read.put(val, top, more)) : Read.Read} &
    {Read.finish(Read.put(val, top, more)) == Read.finish.word(Read.put(val, top, more)) : Maybe<&2, V.Json>})

# by where the value lands
def put_done(_octet, _val, top, _more):
  match top:
    case Read.Start{}:
      ({==}, {==})
    case Read.Root{_}:
      ({==}, {==})
    case Read.Open{Parse.FArr{_, Parse.SValue{}}}:
      ({==}, {==})
    case Read.Open{Parse.FArr{_, Parse.SComma{}}}:
      ({==}, {==})
    case Read.Open{Parse.FArr{_, Parse.SKey{}}}:
      ({==}, {==})
    case Read.Open{Parse.FArr{_, Parse.SColon{}}}:
      ({==}, {==})
    case Read.Open{Parse.FObj{_, _, Parse.SValue{}}}:
      ({==}, {==})
    case Read.Open{Parse.FObj{_, _, Parse.SComma{}}}:
      ({==}, {==})
    case Read.Open{Parse.FObj{_, _, Parse.SKey{}}}:
      ({==}, {==})
    case Read.Open{Parse.FObj{_, _, Parse.SColon{}}}:
      ({==}, {==})

# and so it is after a word, whether it is one or not
law word_done:
  for +octet: U32
  for +val: Maybe<&2, V.Json>
  for +top: Read.Top
  for +more: List<&2, Parse.Frame>
  ({Read.feed(Chr{octet}, Read.put.word(val, top, more)) ==
    Read.after(Read.kind(octet), Chr{octet}, Read.put.word(val, top, more)) : Read.Read} &
    {Read.finish(Read.put.word(val, top, more)) == Read.finish.word(Read.put.word(val, top, more)) : Maybe<&2, V.Json>})

# by whether it is a word
def word_done(octet, val, top, more):
  match val:
    case None{}:
      ({==}, {==})
    case Some{val}:
      put_done(octet, val, top, more)

# the first of two
def fst_of(-aa: Type, -bb: Type, both: aa & bb) -> aa:  # noqa: L001 only the lemmas read it
  (one, _) = both
  one

# the second of two
def snd_of(-aa: Type, -bb: Type, both: aa & bb) -> bb:  # noqa: L001 only the lemmas read it
  (_, other) = both
  other

# the word from an octet that is read, with 1 + `count` before it
def Goes(  # noqa: L001 only the lemmas read it
  +tree: M3.Tree,
  +fuel: Nat,
  +left: Nat,
  +at: U32,
  +count: Nat,
  +top: Read.Top,
  +more: List<&2, Parse.Frame>
) -> Type:
  {Octets.run(fuel, Octets.word(Octets.run.word(left, Octets.mark.word((M3.held(tree), M3.octet(tree, at))), at,
    1n+count), top, more)) ==
    M4.said(M3.octets(tree, left, at), Utf8.Whole{}, open(M3.back(tree, 1n+count, at), top, more)) :
    Maybe<&2, V.Json>}

# the text is over with the word
law stop_end:
  for +tree: M3.Tree
  for +fuel: Nat
  for ih: M4.Agrees(tree, fuel)
  for +at: U32
  for +count: Nat
  for +top: Read.Top
  for +more: List<&2, Parse.Frame>
  for h: {M4.over(fuel, 0n) == True{} : Bool}
  Goes(tree, fuel, 0n, at, count, top, more)

# the word ends with the octets
def stop_end(tree, fuel, ih, at, count, top, more, h):
  +buf = M3.back(tree, 1n+count, at)
  %M4.copy_same(tree, 1n+count, at) :
    {Octets.run(fuel, Octets.word.at(True{}, _, 0n, at, top, more)) == Read.finish(placed(buf, top, more)) :
      Maybe<&2, V.Json>}
  Equal.trans(Maybe<&2, V.Json>,
    Octets.run(fuel, Octets.Here{M3.held(tree), 0n, at, Utf8.Whole{}, placed(buf, top, more)}),
    Read.finish.word(placed(buf, top, more)), Read.finish(placed(buf, top, more)),
    ih(0n, at, Utf8.Whole{}, placed(buf, top, more), h),
    Equal.sym(Maybe<&2, V.Json>, Read.finish(placed(buf, top, more)), Read.finish.word(placed(buf, top, more)),
      snd_of({Read.feed(Chr{0}, placed(buf, top, more)) ==
        Read.after(Read.kind(0), Chr{0}, placed(buf, top, more)) : Read.Read},
        {Read.finish(placed(buf, top, more)) == Read.finish.word(placed(buf, top, more)) : Maybe<&2, V.Json>},
        word_done(0, Read.word(Lex.text(buf)), top, more))))

# an octet that is no character of a word ends it
law ended_fed:
  for +octet: U32
  for +cls: Lex.Class
  for +buf: List<&2, Char>
  for +top: Read.Top
  for +more: List<&2, Parse.Frame>
  for e_cls: {cls == Read.kind(octet) : Lex.Class}
  for h: {Octets.wordy(cls, True{}) == False{} : Bool}
  {Read.after(cls, Chr{octet}, placed(buf, top, more)) == Read.feed(Chr{octet}, open(buf, top, more)) : Read.Read}

# by what the character that ends it is
def ended_fed(octet, cls, buf, top, more, e_cls, h):
  match cls:
    case Lex.COther{}:
      Empty.absurd({Read.after(Lex.COther{}, Chr{octet}, placed(buf, top, more)) ==
        Read.feed(Chr{octet}, open(buf, top, more)) : Read.Read}, Facts.false_true(Equal.sym(Bool, True{}, False{}, h)))
    case Lex.CPunct{+tok}:
      %e_cls :
        {Read.after(Lex.CPunct{tok}, Chr{octet}, placed(buf, top, more)) ==
          Read.in_word(_, Chr{octet}, buf, top, more) : Read.Read}
      {==}
    case Lex.CQuote{}:
      %e_cls :
        {Read.after(Lex.CQuote{}, Chr{octet}, placed(buf, top, more)) ==
          Read.in_word(_, Chr{octet}, buf, top, more) : Read.Read}
      {==}
    case Lex.CBack{}:
      %e_cls :
        {Read.after(Lex.CBack{}, Chr{octet}, placed(buf, top, more)) ==
          Read.in_word(_, Chr{octet}, buf, top, more) : Read.Read}
      {==}
    case Lex.CSpace{}:
      %e_cls :
        {Read.after(Lex.CSpace{}, Chr{octet}, placed(buf, top, more)) ==
          Read.in_word(_, Chr{octet}, buf, top, more) : Read.Read}
      {==}

# an ASCII octet that is no character of a word ends it
law stop_ascii:
  for +tree: M3.Tree
  for +fuel: Nat
  for ih: M4.Agrees(tree, fuel)
  for +left: Nat
  for +at: U32
  for +count: Nat
  for +top: Read.Top
  for +more: List<&2, Parse.Frame>
  for +cls: Lex.Class
  for h: {M4.over(fuel, 1n+left) == True{} : Bool}
  for +e_ascii: {True{} == U32.is_lt(M3.octet(tree, at), 128) : Bool}
  for +e_cls: {cls == Read.kind(M3.octet(tree, at)) : Lex.Class}
  for h_cls: {Octets.wordy(cls, True{}) == False{} : Bool}
  {Octets.run(fuel, Octets.word(Octets.Ran{M3.held(tree), 1n+left, at, 1n+count, M3.octet(tree, at)}, top, more)) ==
    M4.said(M3.octets(tree, 1n+left, at), Utf8.Whole{}, open(M3.back(tree, 1n+count, at), top, more)) :
    Maybe<&2, V.Json>}

# the word is put in its place, and the octet read after it
def stop_ascii(tree, fuel, ih, left, at, count, top, more, cls, h, e_ascii, e_cls, h_cls):
  +buf = M3.back(tree, 1n+count, at)
  +octet = M3.octet(tree, at)
  +rest = M3.octets(tree, left, U32.add(at, 1))
  %e_ascii :
    {Octets.run(fuel, Octets.word.at(_, Octets.copy(1n+count, M3.held(tree), at), 1n+left, at, top, more)) ==
      M4.said(octet <> rest, Utf8.Whole{}, open(buf, top, more)) : Maybe<&2, V.Json>}
  %M4.copy_same(tree, 1n+count, at) :
    {Octets.run(fuel, Octets.word.at(True{}, _, 1n+left, at, top, more)) ==
      M4.said(octet <> rest, Utf8.Whole{}, open(buf, top, more)) : Maybe<&2, V.Json>}
  %M5.ascii_said(octet, rest, open(buf, top, more), e_ascii) :
    {Octets.run(fuel, Octets.Here{M3.held(tree), 1n+left, at, Utf8.Whole{}, placed(buf, top, more)}) == _ :
      Maybe<&2, V.Json>}
  %ended_fed(octet, cls, buf, top, more, e_cls, h_cls) :
    {Octets.run(fuel, Octets.Here{M3.held(tree), 1n+left, at, Utf8.Whole{}, placed(buf, top, more)}) ==
      Read.run(Utf8.text.go(rest, Utf8.Whole{}), _) : Maybe<&2, V.Json>}
  %Equal.sym(Lex.Class, cls, Read.kind(octet), e_cls) :
    {Octets.run(fuel, Octets.Here{M3.held(tree), 1n+left, at, Utf8.Whole{}, placed(buf, top, more)}) ==
      Read.run(Utf8.text.go(rest, Utf8.Whole{}), Read.after(_, Chr{octet}, placed(buf, top, more))) :
      Maybe<&2, V.Json>}
  %fst_of({Read.feed(Chr{octet}, placed(buf, top, more)) ==
    Read.after(Read.kind(octet), Chr{octet}, placed(buf, top, more)) : Read.Read},
    {Read.finish(placed(buf, top, more)) == Read.finish.word(placed(buf, top, more)) : Maybe<&2, V.Json>},
    word_done(octet, Read.word(Lex.text(buf)), top, more)) :
    {Octets.run(fuel, Octets.Here{M3.held(tree), 1n+left, at, Utf8.Whole{}, placed(buf, top, more)}) ==
      Read.run(Utf8.text.go(rest, Utf8.Whole{}), _) : Maybe<&2, V.Json>}
  Equal.trans(Maybe<&2, V.Json>,
    Octets.run(fuel, Octets.Here{M3.held(tree), 1n+left, at, Utf8.Whole{}, placed(buf, top, more)}),
    M4.said(octet <> rest, Utf8.Whole{}, placed(buf, top, more)),
    Read.run(SCon{Chr{octet}, Utf8.text.go(rest, Utf8.Whole{})}, placed(buf, top, more)),
    ih(1n+left, at, Utf8.Whole{}, placed(buf, top, more), h),
    Equal.sym(Maybe<&2, V.Json>, Read.run(SCon{Chr{octet}, Utf8.text.go(rest, Utf8.Whole{})}, placed(buf, top, more)),
      M4.said(octet <> rest, Utf8.Whole{}, placed(buf, top, more)),
      M5.ascii_said(octet, rest, placed(buf, top, more), e_ascii)))

# one that is not ASCII is read by itself, after the characters of the run
law stop_wide:
  for +tree: M3.Tree
  for +fuel: Nat
  for ih: M4.Agrees(tree, fuel)
  for +left: Nat
  for +at: U32
  for +count: Nat
  for +top: Read.Top
  for +more: List<&2, Parse.Frame>
  for h: {M4.over(fuel, 1n+left) == True{} : Bool}
  for e_ascii: {False{} == U32.is_lt(M3.octet(tree, at), 128) : Bool}
  {Octets.run(fuel, Octets.word(Octets.Ran{M3.held(tree), 1n+left, at, 1n+count, M3.octet(tree, at)}, top, more)) ==
    M4.said(M3.octets(tree, 1n+left, at), Utf8.Whole{}, open(M3.back(tree, 1n+count, at), top, more)) :
    Maybe<&2, V.Json>}

# the word stays open
def stop_wide(tree, fuel, ih, left, at, count, top, more, h, e_ascii):
  +buf = M3.back(tree, 1n+count, at)
  %e_ascii :
    {Octets.run(fuel, Octets.word.at(_, Octets.copy(1n+count, M3.held(tree), at), 1n+left, at, top, more)) ==
      M4.said(M3.octets(tree, 1n+left, at), Utf8.Whole{}, open(buf, top, more)) : Maybe<&2, V.Json>}
  %M4.copy_same(tree, 1n+count, at) :
    {Octets.run(fuel, Octets.word.at(False{}, _, 1n+left, at, top, more)) ==
      M4.said(M3.octets(tree, 1n+left, at), Utf8.Whole{}, open(buf, top, more)) : Maybe<&2, V.Json>}
  %Equal.sym(List<&2, Char>, Octets.onto(Lex.text(buf), []), buf, Equal.trans(List<&2, Char>,
    Octets.onto(Lex.text(buf), []), M4.join(buf, []), buf, M4.onto_text(buf, []), M4.join_nil(buf))) :
    {Octets.run(fuel, Octets.Here{M3.held(tree), 1n+left, at, Utf8.Whole{},
      open(_, top, more)}) ==
      M4.said(M3.octets(tree, 1n+left, at), Utf8.Whole{}, open(buf, top, more)) : Maybe<&2, V.Json>}
  ih(1n+left, at, Utf8.Whole{}, open(buf, top, more), h)

law word_same.next:
  for +tree: M3.Tree
  for +fuel: Nat
  for ih: M4.Agrees(tree, fuel)
  for +left: Nat
  for +at: U32
  for +count: Nat
  for +top: Read.Top
  for +more: List<&2, Parse.Frame>
  for h: {M4.over(fuel, 1n+left) == True{} : Bool}
  for +cls: Lex.Class
  for ascii: Bool
  for e_cls: {cls == Read.kind(M3.octet(tree, at)) : Lex.Class}
  for e_ascii: {ascii == U32.is_lt(M3.octet(tree, at), 128) : Bool}
  for go: M4.Agrees(tree, fuel) -> Goes(tree, fuel, left, U32.add(at, 1), 1n+count, top, more)
  {Octets.run(fuel, Octets.word(Octets.run.word(1n+left, Octets.Mark{M3.held(tree), M3.octet(tree, at),
    Octets.wordy(cls, ascii)}, at, 1n+count), top, more)) ==
    M4.said(M3.octets(tree, 1n+left, at), Utf8.Whole{}, open(M3.back(tree, 1n+count, at), top, more)) :
    Maybe<&2, V.Json>}

def word_same.next(tree, fuel, ih, left, at, count, top, more, h, cls, ascii, e_cls, e_ascii, go):
  match cls ascii:
    case Lex.CPunct{+tok} True{}:
      stop_ascii(tree, fuel, ih, left, at, count, top, more, Lex.CPunct{tok}, h, e_ascii, e_cls, {==})
    case Lex.CQuote{} True{}:
      stop_ascii(tree, fuel, ih, left, at, count, top, more, Lex.CQuote{}, h, e_ascii, e_cls, {==})
    case Lex.CBack{} True{}:
      stop_ascii(tree, fuel, ih, left, at, count, top, more, Lex.CBack{}, h, e_ascii, e_cls, {==})
    case Lex.CSpace{} True{}:
      stop_ascii(tree, fuel, ih, left, at, count, top, more, Lex.CSpace{}, h, e_ascii, e_cls, {==})
    case Lex.CPunct{_} False{}:
      stop_wide(tree, fuel, ih, left, at, count, top, more, h, e_ascii)
    case Lex.CQuote{} False{}:
      stop_wide(tree, fuel, ih, left, at, count, top, more, h, e_ascii)
    case Lex.CBack{} False{}:
      stop_wide(tree, fuel, ih, left, at, count, top, more, h, e_ascii)
    case Lex.CSpace{} False{}:
      stop_wide(tree, fuel, ih, left, at, count, top, more, h, e_ascii)
    case Lex.COther{} False{}:
      stop_wide(tree, fuel, ih, left, at, count, top, more, h, e_ascii)
    case Lex.COther{} True{}:
      +buf = M3.back(tree, 1n+count, at)
      +octet = M3.octet(tree, at)
      +rest = M3.octets(tree, left, U32.add(at, 1))
      %M3.peek_same(tree, U32.add(at, 1)) :
        {Octets.run(fuel, Octets.word(Octets.run.word(left, Octets.mark.word(_), U32.add(at, 1), 2n+count), top,
          more)) == M4.said(octet <> rest, Utf8.Whole{}, open(buf, top, more)) : Maybe<&2, V.Json>}
      %M5.ascii_said(octet, rest, open(buf, top, more), e_ascii) :
        {Octets.run(fuel, Octets.word(Octets.run.word(left, Octets.mark.word((M3.held(tree), M3.octet(tree,
          U32.add(at, 1)))), U32.add(at, 1), 2n+count), top, more)) == _ : Maybe<&2, V.Json>}
      %e_cls :
        {Octets.run(fuel, Octets.word(Octets.run.word(left, Octets.mark.word((M3.held(tree), M3.octet(tree,
          U32.add(at, 1)))), U32.add(at, 1), 2n+count), top, more)) ==
          Read.run(Utf8.text.go(rest, Utf8.Whole{}), Read.in_word(_, Chr{octet}, buf, top, more)) : Maybe<&2, V.Json>}
      %Equal.sym(List<&2, Char>, Chr{octet} <> buf, M3.back(tree, 2n+count, U32.add(at, 1)),
        M3.back_more(tree, 1n+count, at)) :
        {Octets.run(fuel, Octets.word(Octets.run.word(left, Octets.mark.word((M3.held(tree), M3.octet(tree,
          U32.add(at, 1)))), U32.add(at, 1), 2n+count), top, more)) ==
          Read.run(Utf8.text.go(rest, Utf8.Whole{}), open(_, top, more)) : Maybe<&2, V.Json>}
      go(ih)

# a word, from an octet after its first
law word_same.go:
  for left: Nat
  for +tree: M3.Tree
  for +fuel: Nat
  for ih: M4.Agrees(tree, fuel)
  for +at: U32
  for +count: Nat
  for +top: Read.Top
  for +more: List<&2, Parse.Frame>
  for +h: {M4.over(fuel, left) == True{} : Bool}
  Goes(tree, fuel, left, at, count, top, more)

def word_same.go(left, tree, fuel, ih, at, count, top, more, h):
  match left:
    case 0n:
      stop_end(tree, fuel, ih, at, count, top, more, h)
    case 1n+left:
      +left = left
      word_same.next(tree, fuel, ih, left, at, count, top, more, h, Read.kind(M3.octet(tree, at)),
        U32.is_lt(M3.octet(tree, at), 128), {==}, {==},
        ih => word_same.go(left, tree, fuel, ih, U32.add(at, 1), 1n+count, top, more, M4.over_less(fuel, left, h)))
