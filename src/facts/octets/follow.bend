# the octet reader against the reader on the text of the octets, from anywhere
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
import ./word.bend as M6

# one that is a token by itself, a space, or the quote a string starts with
law between_same.one:
  for +tree: M3.Tree
  for +fuel: Nat
  for ih: M4.Agrees(tree, fuel)
  for +left: Nat
  for +at: U32
  for +top: Read.Top
  for +more: List<&2, Parse.Frame>
  for h: {M4.over(fuel, left) == True{} : Bool}
  for +cls: Lex.Class
  for e_ascii: {True{} == U32.is_lt(M3.octet(tree, at), 128) : Bool}
  for e_cls: {cls == Read.kind(M3.octet(tree, at)) : Lex.Class}
  {Octets.run(fuel, Octets.Here{M3.held(tree), left, U32.add(at, 1), Utf8.Whole{},
    Read.between(cls, Chr{M3.octet(tree, at)}, top, more)}) ==
    M4.said(M3.octets(tree, 1n+left, at), Utf8.Whole{}, Read.idle(top, more)) : Maybe<&2, V.Json>}

def between_same.one(tree, fuel, ih, left, at, top, more, h, cls, e_ascii, e_cls):
  +octet = M3.octet(tree, at)
  +rest = M3.octets(tree, left, U32.add(at, 1))
  %M5.ascii_said(octet, rest, Read.idle(top, more), e_ascii) :
    {Octets.run(fuel, Octets.Here{M3.held(tree), left, U32.add(at, 1), Utf8.Whole{},
      Read.between(cls, Chr{octet}, top, more)}) == _ : Maybe<&2, V.Json>}
  %e_cls :
    {Octets.run(fuel, Octets.Here{M3.held(tree), left, U32.add(at, 1), Utf8.Whole{},
      Read.between(cls, Chr{octet}, top, more)}) ==
      Read.run(Utf8.text.go(rest, Utf8.Whole{}), Read.between(_, Chr{octet}, top, more)) : Maybe<&2, V.Json>}
  ih(left, U32.add(at, 1), Utf8.Whole{}, Read.between(cls, Chr{octet}, top, more), h)

# an octet between tokens, once it is known what it is
law between_same:
  for +tree: M3.Tree
  for +fuel: Nat
  for ih: M4.Agrees(tree, fuel)
  for +left: Nat
  for +at: U32
  for +top: Read.Top
  for +more: List<&2, Parse.Frame>
  for h: {M4.over(fuel, left) == True{} : Bool}
  for ascii: Bool
  for +cls: Lex.Class
  for e_ascii: {ascii == U32.is_lt(M3.octet(tree, at), 128) : Bool}
  for e_cls: {cls == Read.kind(M3.octet(tree, at)) : Lex.Class}
  {Octets.run(fuel, Octets.between(ascii, cls, M3.held(tree), M3.octet(tree, at), left, at, top, more)) ==
    M4.said(M3.octets(tree, 1n+left, at), Utf8.Whole{}, Read.idle(top, more)) : Maybe<&2, V.Json>}

# by whether it is ASCII, and what it is
def between_same(tree, fuel, ih, left, at, top, more, h, ascii, cls, e_ascii, e_cls):
  match ascii cls:
    case False{} _:
      M4.one_same(tree, fuel, ih, M3.octet(tree, at), left, at, Utf8.Whole{}, Read.idle(top, more), h)
    case True{} Lex.COther{}:
      +octet = M3.octet(tree, at)
      +rest = M3.octets(tree, left, U32.add(at, 1))
      %M3.peek_same(tree, U32.add(at, 1)) :
        {Octets.run(fuel, Octets.word(Octets.run.word(left, Octets.mark.word(_), U32.add(at, 1), 1n), top, more)) ==
          M4.said(octet <> rest, Utf8.Whole{}, Read.idle(top, more)) : Maybe<&2, V.Json>}
      %M5.ascii_said(octet, rest, Read.idle(top, more), e_ascii) :
        {Octets.run(fuel, Octets.word(Octets.run.word(left, Octets.mark.word((M3.held(tree), M3.octet(tree,
          U32.add(at, 1)))), U32.add(at, 1), 1n), top, more)) == _ : Maybe<&2, V.Json>}
      %e_cls :
        {Octets.run(fuel, Octets.word(Octets.run.word(left, Octets.mark.word((M3.held(tree), M3.octet(tree,
          U32.add(at, 1)))), U32.add(at, 1), 1n), top, more)) ==
          Read.run(Utf8.text.go(rest, Utf8.Whole{}), Read.between(_, Chr{octet}, top, more)) : Maybe<&2, V.Json>}
      %Equal.sym(List<&2, Char>, [Chr{octet}], M3.back(tree, 1n, U32.add(at, 1)), M3.back_more(tree, 0n, at)) :
        {Octets.run(fuel, Octets.word(Octets.run.word(left, Octets.mark.word((M3.held(tree), M3.octet(tree,
          U32.add(at, 1)))), U32.add(at, 1), 1n), top, more)) ==
          Read.run(Utf8.text.go(rest, Utf8.Whole{}), M6.open(_, top, more)) : Maybe<&2, V.Json>}
      M6.word_same.go(left, tree, fuel, ih, U32.add(at, 1), 0n, top, more, h)
    case True{} Lex.CPunct{+tok}:
      between_same.one(tree, fuel, ih, left, at, top, more, h, Lex.CPunct{tok}, e_ascii, e_cls)
    case True{} Lex.CQuote{}:
      between_same.one(tree, fuel, ih, left, at, top, more, h, Lex.CQuote{}, e_ascii, e_cls)
    case True{} Lex.CBack{}:
      between_same.one(tree, fuel, ih, left, at, top, more, h, Lex.CBack{}, e_ascii, e_cls)
    case True{} Lex.CSpace{}:
      between_same.one(tree, fuel, ih, left, at, top, more, h, Lex.CSpace{}, e_ascii, e_cls)

# from between tokens, whatever the characters kept there
law idle_same:
  for +tree: M3.Tree
  for +fuel: Nat
  for ih: M4.Agrees(tree, fuel)
  for +left: Nat
  for +at: U32
  for buf: List<&2, Char>
  for +top: Read.Top
  for +more: List<&2, Parse.Frame>
  for h: {M4.over(fuel, left) == True{} : Bool}
  {Octets.run(fuel, Octets.idle(Octets.peek(M3.held(tree), at), left, at, top, more)) ==
    M4.said(M3.octets(tree, 1n+left, at), Utf8.Whole{}, Read.Read{Lex.Idle{}, buf, top, more}) : Maybe<&2, V.Json>}

# by the octet at the place
def idle_same(tree, fuel, ih, left, at, buf, top, more, h):
  %M3.peek_same(tree, at) :
    {Octets.run(fuel, Octets.idle(_, left, at, top, more)) ==
      M4.said(M3.octets(tree, 1n+left, at), Utf8.Whole{}, Read.Read{Lex.Idle{}, buf, top, more}) : Maybe<&2, V.Json>}
  %M4.run_idle(Utf8.text.go(M3.octets(tree, 1n+left, at), Utf8.Whole{}), buf, top, more) :
    {Octets.run(fuel, Octets.idle((M3.held(tree), M3.octet(tree, at)), left, at, top, more)) == _ : Maybe<&2, V.Json>}
  between_same(tree, fuel, ih, left, at, top, more, h, U32.is_lt(M3.octet(tree, at), 128),
    Read.kind(M3.octet(tree, at)), {==}, {==})

# there is fuel left when there was enough for more octets
law over_none:
  for fuel: Nat
  for left: Nat
  for h: {M4.over(fuel, left) == True{} : Bool}
  {M4.over(fuel, 0n) == True{} : Bool}

# by both numbers
def over_none(fuel, left, h):
  match fuel:
    case 0n:
      h
    case 1n+_:
      {==}

# one octet by itself, as an array gives it
law alone_same:
  for +tree: M3.Tree
  for +fuel: Nat
  for ih: M4.Agrees(tree, fuel)
  for +left: Nat
  for +at: U32
  for +utf: Utf8.Utf
  for +rd: Read.Read
  for h: {M4.over(fuel, left) == True{} : Bool}
  {Octets.run(fuel, Octets.one(Octets.peek(M3.held(tree), at), left, at, utf, rd)) ==
    M4.said(M3.octets(tree, 1n+left, at), utf, rd) : Maybe<&2, V.Json>}

# the octet is read by itself
def alone_same(tree, fuel, ih, left, at, utf, rd, h):
  %M3.peek_same(tree, at) :
    {Octets.run(fuel, Octets.one(_, left, at, utf, rd)) == M4.said(M3.octets(tree, 1n+left, at), utf, rd) :
      Maybe<&2, V.Json>}
  M4.one_same(tree, fuel, ih, M3.octet(tree, at), left, at, utf, rd, h)

# a rejected text's octets give nothing
law bad_same:
  for +octets: List<&2, U32>
  for +utf: Utf8.Utf
  for +buf: List<&2, Char>
  for +top: Read.Top
  for +more: List<&2, Parse.Frame>
  {None{} == M4.said(octets, utf, Read.Read{Lex.Bad{}, buf, top, more}) : Maybe<&2, V.Json>}

# a rejected text stays one
def bad_same(octets, utf, buf, top, more):
  Equal.sym(Maybe<&2, V.Json>, M4.said(octets, utf, Read.Read{Lex.Bad{}, buf, top, more}), None{},
    M4.run_bad(Utf8.text.go(octets, utf), buf, top, more))

# one step, when there is an octet left
law step_same:
  for +tree: M3.Tree
  for +fuel: Nat
  for ih: M4.Agrees(tree, fuel)
  for +left: Nat
  for +at: U32
  for utf: Utf8.Utf
  for rd: Read.Read
  for +h: {M4.over(fuel, left) == True{} : Bool}
  {Octets.run(1n+fuel, Octets.Here{M3.held(tree), 1n+left, at, utf, rd}) ==
    M4.said(M3.octets(tree, 1n+left, at), utf, rd) : Maybe<&2, V.Json>}

# by where the reader is
def step_same(tree, fuel, ih, left, at, utf, rd, h):
  match utf rd:
    case Utf8.Whole{} Read.Read{Lex.Idle{}, +buf, +top, +more}:
      idle_same(tree, fuel, ih, left, at, buf, top, more, h)
    case Utf8.Whole{} Read.Read{Lex.Str{}, +buf, +top, +more}:
      M5.str_same(tree, fuel, ih, left, at, buf, top, more, h, over_none(fuel, left, h))
    case Utf8.Part{+cp, +after, +lo, +last} Read.Read{Lex.Idle{}, +buf, +top, +more}:
      alone_same(tree, fuel, ih, left, at, Utf8.Part{cp, after, lo, last}, Read.Read{Lex.Idle{}, buf, top, more}, h)
    case Utf8.Part{+cp, +after, +lo, +last} Read.Read{Lex.Str{}, +buf, +top, +more}:
      alone_same(tree, fuel, ih, left, at, Utf8.Part{cp, after, lo, last}, Read.Read{Lex.Str{}, buf, top, more}, h)
    case +utf Read.Read{Lex.Bad{}, +buf, +top, +more}:
      bad_same(M3.octets(tree, 1n+left, at), utf, buf, top, more)
    case +utf Read.Read{Lex.Word{}, +buf, +top, +more}:
      alone_same(tree, fuel, ih, left, at, utf, Read.Read{Lex.Word{}, buf, top, more}, h)
    case +utf Read.Read{Lex.Esc{}, +buf, +top, +more}:
      alone_same(tree, fuel, ih, left, at, utf, Read.Read{Lex.Esc{}, buf, top, more}, h)
    case +utf Read.Read{Lex.Uni{+need, +acc}, +buf, +top, +more}:
      alone_same(tree, fuel, ih, left, at, utf, Read.Read{Lex.Uni{need, acc}, buf, top, more}, h)
    case +utf Read.Read{Lex.Hi{+hi}, +buf, +top, +more}:
      alone_same(tree, fuel, ih, left, at, utf, Read.Read{Lex.Hi{hi}, buf, top, more}, h)
    case +utf Read.Read{Lex.HiEsc{+hi}, +buf, +top, +more}:
      alone_same(tree, fuel, ih, left, at, utf, Read.Read{Lex.HiEsc{hi}, buf, top, more}, h)
    case +utf Read.Read{Lex.Lo{+need, +acc, +hi}, +buf, +top, +more}:
      alone_same(tree, fuel, ih, left, at, utf, Read.Read{Lex.Lo{need, acc, hi}, buf, top, more}, h)

# the end, when there is none
law ended_same:
  for +tree: M3.Tree
  for +at: U32
  for utf: Utf8.Utf
  for rd: Read.Read
  for -fuel: Nat
  {Octets.run(1n+fuel, Octets.Here{M3.held(tree), 0n, at, utf, rd}) == M4.said([], utf, rd) : Maybe<&2, V.Json>}

# by the state at the end
def ended_same(tree, at, utf, rd, fuel):
  match utf rd:
    case +utf Read.Read{Lex.Bad{}, +buf, +top, +more}:
      bad_same([], utf, buf, top, more)
    case Utf8.Whole{} Read.Read{Lex.Idle{}, _, _, _}:
      {==}
    case Utf8.Whole{} Read.Read{Lex.Str{}, _, _, _}:
      {==}
    case Utf8.Whole{} Read.Read{Lex.Word{}, _, _, _}:
      {==}
    case Utf8.Whole{} Read.Read{Lex.Esc{}, _, _, _}:
      {==}
    case Utf8.Whole{} Read.Read{Lex.Uni{_, _}, _, _, _}:
      {==}
    case Utf8.Whole{} Read.Read{Lex.Hi{_}, _, _, _}:
      {==}
    case Utf8.Whole{} Read.Read{Lex.HiEsc{_}, _, _, _}:
      {==}
    case Utf8.Whole{} Read.Read{Lex.Lo{_, _, _}, _, _, _}:
      {==}
    case Utf8.Part{_, _, _, _} Read.Read{Lex.Idle{}, _, _, _}:
      {==}
    case Utf8.Part{_, _, _, _} Read.Read{Lex.Str{}, _, _, _}:
      {==}
    case Utf8.Part{_, _, _, _} Read.Read{Lex.Word{}, _, _, _}:
      {==}
    case Utf8.Part{_, _, _, _} Read.Read{Lex.Esc{}, _, _, _}:
      {==}
    case Utf8.Part{_, _, _, _} Read.Read{Lex.Uni{_, _}, _, _, _}:
      {==}
    case Utf8.Part{_, _, _, _} Read.Read{Lex.Hi{_}, _, _, _}:
      {==}
    case Utf8.Part{_, _, _, _} Read.Read{Lex.HiEsc{_}, _, _, _}:
      {==}
    case Utf8.Part{_, _, _, _} Read.Read{Lex.Lo{_, _, _}, _, _, _}:
      {==}

# the octets left, from where the decoding and the reader stand
law run_same:
  for fuel: Nat
  for +tree: M3.Tree
  for left: Nat
  for +at: U32
  for +utf: Utf8.Utf
  for +rd: Read.Read
  for +h: {M4.over(fuel, left) == True{} : Bool}
  {Octets.run(fuel, Octets.Here{M3.held(tree), left, at, utf, rd}) == M4.said(M3.octets(tree, left, at), utf, rd) :
    Maybe<&2, V.Json>}

# by the fuel and the octets left
def run_same(fuel, tree, left, at, utf, rd, h):
  match fuel left:
    case 0n +left:
      Empty.absurd({None{} == M4.said(M3.octets(tree, left, at), utf, rd) : Maybe<&2, V.Json>}, Facts.false_true(h))
    case 1n+fuel 0n:
      ended_same(tree, at, utf, rd, fuel)
    case 1n+fuel 1n+left:
      +fuel = fuel
      +left = left
      step_same(tree, fuel, left => at => utf => rd => h => run_same(fuel, tree, left, at, utf, rd, h), left, at, utf,
        rd, h)

# there is one more fuel than octets
law over_one:
  for left: Nat
  {M4.over(1n+left, left) == True{} : Bool}

# by the number
def over_one(left):
  match left:
    case 0n:
      {==}
    case 1n+left:
      over_one(left)

# a text's octets give what the text does
law parse_same:
  for +tree: M3.Tree
  for +len: U32
  {Octets.parse(len, M3.held(tree)) == Read.parse(Utf8.text(Octets.octets(len, M3.held(tree)))) : Maybe<&2, V.Json>}

# the run from the start of the text
def parse_same(tree, len):
  %M3.octets_same(tree, len) :
    {Octets.parse(len, M3.held(tree)) == Read.parse(Utf8.text(_)) : Maybe<&2, V.Json>}
  run_same(1n+U32.to_nat(len), tree, U32.to_nat(len), 0, Utf8.Whole{}, Read.idle(Read.Start{}, []),
    over_one(U32.to_nat(len)))
