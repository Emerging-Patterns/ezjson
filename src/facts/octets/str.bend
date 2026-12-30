# the octet reader in a string: the octets that stand for themselves at once
import Base
import ../../value.bend as V
import ../../lex.bend as Lex
import ../../parse.bend as Parse
import ../../read.bend as Read
import ../../utf8.bend as Utf8
import ../../octets.bend as Octets
import ../words.bend as Words
import ./held.bend as M3
import ./fed.bend as M4

# a string that is open, with these characters
def open(  # noqa: L001
  buf: List<&2, Char>,
  top: Read.Top,
  more: List<&2, Parse.Frame>
) -> Read.Read:
  Read.Read{Lex.Str{}, buf, top, more}

# the run is over: its characters are kept, and the octet after it is read
law stop.one:
  for +tree: M3.Tree
  for +fuel: Nat
  for ih: M4.Agrees(tree, fuel)
  for +left: Nat
  for +at: U32
  for +xs: List<&2, Char>
  for +buf: List<&2, Char>
  for +top: Read.Top
  for +more: List<&2, Parse.Frame>
  for h: {M4.over(fuel, left) == True{} : Bool}
  {Octets.run(fuel, Octets.one((M3.held(tree), M3.octet(tree, at)), left, at, Utf8.Whole{},
    open(Octets.onto(Lex.text(xs), buf), top, more))) ==
    M4.said(M3.octets(tree, 1n+left, at), Utf8.Whole{}, open(M4.join(xs, buf), top, more)) : Maybe<&2, V.Json>}

def stop.one(tree, fuel, ih, left, at, xs, buf, top, more, h):
  %M4.onto_text(xs, buf) :
    {Octets.run(fuel, Octets.one((M3.held(tree), M3.octet(tree, at)), left, at, Utf8.Whole{},
      open(Octets.onto(Lex.text(xs), buf), top, more))) ==
      M4.said(M3.octets(tree, 1n+left, at), Utf8.Whole{}, open(_, top, more)) : Maybe<&2, V.Json>}
  M4.one_same(tree, fuel, ih, M3.octet(tree, at), left, at, Utf8.Whole{},
    open(Octets.onto(Lex.text(xs), buf), top, more), h)

# or the string is over with it, and is the run
law stop.at:
  for +tree: M3.Tree
  for +fuel: Nat
  for ih: M4.Agrees(tree, fuel)
  for +left: Nat
  for +at: U32
  for +xs: List<&2, Char>
  for +buf: List<&2, Char>
  for +top: Read.Top
  for +more: List<&2, Parse.Frame>
  for h: {M4.over(fuel, left) == True{} : Bool}
  for quote: Bool
  for eq: {U32.is_eq(M3.octet(tree, at), 34) == quote : Bool}
  {Octets.run(fuel, Octets.str.at(quote, (M3.held(tree), Lex.text(xs)), left, at, M3.octet(tree, at), buf, top,
    more)) ==
    M4.said(M3.octets(tree, 1n+left, at), Utf8.Whole{}, open(M4.join(xs, buf), top, more)) : Maybe<&2, V.Json>}

def stop.at(tree, fuel, ih, left, at, xs, buf, top, more, h, quote, eq):
  match buf quote:
    case Nil{} True{}:
      %Equal.sym(U32, M3.octet(tree, at), 34, Words.ueq(M3.octet(tree, at), 34, eq)) :
        {Octets.run(fuel, Octets.Here{M3.held(tree), left, U32.add(at, 1), Utf8.Whole{},
          Read.put.str(Lex.text(xs), top, more)}) ==
          M4.said(_ <> M3.octets(tree, left, U32.add(at, 1)), Utf8.Whole{}, open(M4.join(xs, []), top, more)) :
          Maybe<&2, V.Json>}
      %Equal.sym(List<&2, Char>, M4.join(xs, []), xs, M4.join_nil(xs)) :
        {Octets.run(fuel, Octets.Here{M3.held(tree), left, U32.add(at, 1), Utf8.Whole{},
          Read.put.str(Lex.text(xs), top, more)}) ==
          M4.said(34 <> M3.octets(tree, left, U32.add(at, 1)), Utf8.Whole{}, open(_, top, more)) : Maybe<&2, V.Json>}
      ih(left, U32.add(at, 1), Utf8.Whole{}, Read.put.str(Lex.text(xs), top, more), h)
    case Nil{} False{}:
      stop.one(tree, fuel, ih, left, at, xs, [], top, more, h)
    case Con{+ch, +buf} True{}:
      stop.one(tree, fuel, ih, left, at, xs, ch <> buf, top, more, h)
    case Con{+ch, +buf} False{}:
      stop.one(tree, fuel, ih, left, at, xs, ch <> buf, top, more, h)

# the run is over: its characters are kept, whatever stood before them
law stop:
  for +tree: M3.Tree
  for +fuel: Nat
  for ih: M4.Agrees(tree, fuel)
  for +left: Nat
  for +at: U32
  for +count: Nat
  for +buf: List<&2, Char>
  for +top: Read.Top
  for +more: List<&2, Parse.Frame>
  for h: {M4.over(fuel, left) == True{} : Bool}
  {Octets.run(fuel, Octets.str(Octets.Ran{M3.held(tree), 1n+left, at, count, M3.octet(tree, at)}, buf, top, more)) ==
    M4.said(M3.octets(tree, 1n+left, at), Utf8.Whole{}, open(M4.join(M3.back(tree, count, at), buf), top, more)) :
    Maybe<&2, V.Json>}

# by the copy, and what stood before
def stop(tree, fuel, ih, left, at, count, buf, top, more, h):
  %M4.copy_same(tree, count, at) :
    {Octets.run(fuel, Octets.str.at(U32.is_eq(M3.octet(tree, at), 34), _, left, at, M3.octet(tree, at), buf, top,
      more)) ==
      M4.said(M3.octets(tree, 1n+left, at), Utf8.Whole{}, open(M4.join(M3.back(tree, count, at), buf), top, more)) :
      Maybe<&2, V.Json>}
  stop.at(tree, fuel, ih, left, at, M3.back(tree, count, at), buf, top, more, h,
    U32.is_eq(M3.octet(tree, at), 34), {==})

# the reader on an octet that stands for itself
law plain_fed:
  for +octet: U32
  for -txt: String
  for +buf: List<&2, Char>
  for +top: Read.Top
  for +more: List<&2, Parse.Frame>
  for e_quote: {False{} == U32.is_eq(octet, 34) : Bool}
  for e_back: {False{} == U32.is_eq(octet, 92) : Bool}
  for e_ctrl: {False{} == U32.is_lt(octet, 32) : Bool}
  {Read.run(txt, open(Chr{octet} <> buf, top, more)) == Read.run(SCon{Chr{octet}, txt}, open(buf, top, more)) :
    Maybe<&2, V.Json>}

# the reader keeps a character that stands for itself
def plain_fed(octet, txt, buf, top, more, e_quote, e_back, e_ctrl):
  %e_quote :
    {Read.run(txt, open(Chr{octet} <> buf, top, more)) ==
      Read.run(txt, Read.in_str(_, U32.is_eq(octet, 92), U32.is_lt(octet, 32), Chr{octet}, buf, top, more)) :
      Maybe<&2, V.Json>}
  %e_back :
    {Read.run(txt, open(Chr{octet} <> buf, top, more)) ==
      Read.run(txt, Read.in_str(False{}, _, U32.is_lt(octet, 32), Chr{octet}, buf, top, more)) : Maybe<&2, V.Json>}
  %e_ctrl :
    {Read.run(txt, open(Chr{octet} <> buf, top, more)) ==
      Read.run(txt, Read.in_str(False{}, False{}, _, Chr{octet}, buf, top, more)) : Maybe<&2, V.Json>}
  {==}

# an ASCII octet is a character
law ascii_said:
  for +octet: U32
  for +octets: List<&2, U32>
  for +rd: Read.Read
  for e: {True{} == U32.is_lt(octet, 128) : Bool}
  {Read.run(SCon{Chr{octet}, Utf8.text.go(octets, Utf8.Whole{})}, rd) == M4.said(octet <> octets, Utf8.Whole{}, rd) :
    Maybe<&2, V.Json>}

# the decoder gives an ASCII octet as it is
def ascii_said(octet, octets, rd, e):
  %e :
    {Read.run(SCon{Chr{octet}, Utf8.text.go(octets, Utf8.Whole{})}, rd) ==
      Read.run(Utf8.text.on(Utf8.step.lead(octet, Utf8.lead.ascii(octet, _)), utf => Utf8.text.go(octets, utf)), rd) :
      Maybe<&2, V.Json>}
  {==}

# the string from an octet that is read, with `count` before it in the run
def Goes(  # noqa: L001 only the lemmas read it
  +tree: M3.Tree,
  +fuel: Nat,
  +left: Nat,
  +at: U32,
  +count: Nat,
  +buf: List<&2, Char>,
  +top: Read.Top,
  +more: List<&2, Parse.Frame>
) -> Type:
  {Octets.run(fuel, Octets.str(Octets.run.str(left, Octets.mark.str((M3.held(tree), M3.octet(tree, at))), at, count),
    buf, top, more)) ==
    M4.said(M3.octets(tree, left, at), Utf8.Whole{}, open(M4.join(M3.back(tree, count, at), buf), top, more)) :
    Maybe<&2, V.Json>}

law str_same.next:
  for +tree: M3.Tree
  for +fuel: Nat
  for ih: M4.Agrees(tree, fuel)
  for +left: Nat
  for +at: U32
  for +count: Nat
  for +buf: List<&2, Char>
  for +top: Read.Top
  for +more: List<&2, Parse.Frame>
  for h: {M4.over(fuel, left) == True{} : Bool}
  for quote: Bool
  for back: Bool
  for ctrl: Bool
  for ascii: Bool
  for e_quote: {quote == U32.is_eq(M3.octet(tree, at), 34) : Bool}
  for e_back: {back == U32.is_eq(M3.octet(tree, at), 92) : Bool}
  for e_ctrl: {ctrl == U32.is_lt(M3.octet(tree, at), 32) : Bool}
  for e_ascii: {ascii == U32.is_lt(M3.octet(tree, at), 128) : Bool}
  for go: M4.Agrees(tree, fuel) -> Goes(tree, fuel, left, U32.add(at, 1), 1n+count, buf, top, more)
  {Octets.run(fuel, Octets.str(Octets.run.str(1n+left, Octets.Mark{M3.held(tree), M3.octet(tree, at),
    Octets.plain(quote, back, ctrl, ascii)}, at, count), buf, top, more)) ==
    M4.said(M3.octets(tree, 1n+left, at), Utf8.Whole{}, open(M4.join(M3.back(tree, count, at), buf), top, more)) :
    Maybe<&2, V.Json>}

def str_same.next(
  tree,
  fuel,
  ih,
  left,
  at,
  count,
  buf,
  top,
  more,
  h,
  quote,
  back,
  ctrl,
  ascii,
  e_quote,
  e_back,
  e_ctrl,
  e_ascii,
  go
):
  match quote back ctrl ascii:
    case True{} _ _ _:
      stop(tree, fuel, ih, left, at, count, buf, top, more, h)
    case False{} True{} _ _:
      stop(tree, fuel, ih, left, at, count, buf, top, more, h)
    case False{} False{} True{} _:
      stop(tree, fuel, ih, left, at, count, buf, top, more, h)
    case False{} False{} False{} False{}:
      stop(tree, fuel, ih, left, at, count, buf, top, more, h)
    case False{} False{} False{} True{}:
      %ascii_said(M3.octet(tree, at), M3.octets(tree, left, U32.add(at, 1)),
        open(M4.join(M3.back(tree, count, at), buf), top, more), e_ascii) :
        {Octets.run(fuel, Octets.str(Octets.run.str(left, Octets.mark.str(Octets.peek(M3.held(tree), U32.add(at, 1))),
          U32.add(at, 1), 1n+count), buf, top, more)) == _ : Maybe<&2, V.Json>}
      %plain_fed(M3.octet(tree, at), Utf8.text.go(M3.octets(tree, left, U32.add(at, 1)), Utf8.Whole{}),
        M4.join(M3.back(tree, count, at), buf), top, more, e_quote, e_back, e_ctrl) :
        {Octets.run(fuel, Octets.str(Octets.run.str(left, Octets.mark.str(Octets.peek(M3.held(tree), U32.add(at, 1))),
          U32.add(at, 1), 1n+count), buf, top, more)) == _ : Maybe<&2, V.Json>}
      %M3.peek_same(tree, U32.add(at, 1)) :
        {Octets.run(fuel, Octets.str(Octets.run.str(left, Octets.mark.str(_), U32.add(at, 1), 1n+count), buf, top,
          more)) ==
          M4.said(M3.octets(tree, left, U32.add(at, 1)), Utf8.Whole{},
            open(M4.join(Chr{M3.octet(tree, at)} <> M3.back(tree, count, at), buf), top, more)) : Maybe<&2, V.Json>}
      %Equal.sym(List<&2, Char>, Chr{M3.octet(tree, at)} <> M3.back(tree, count, at),
        M3.back(tree, 1n+count, U32.add(at, 1)), M3.back_more(tree, count, at)) :
        {Octets.run(fuel, Octets.str(Octets.run.str(left, Octets.mark.str((M3.held(tree), M3.octet(tree, U32.add(at,
          1)))), U32.add(at, 1), 1n+count), buf, top, more)) ==
          M4.said(M3.octets(tree, left, U32.add(at, 1)), Utf8.Whole{}, open(M4.join(_, buf), top, more)) :
          Maybe<&2, V.Json>}
      go(ih)

law str_same.go:
  for left: Nat
  for +tree: M3.Tree
  for +fuel: Nat
  for ih: M4.Agrees(tree, fuel)
  for +at: U32
  for +count: Nat
  for +buf: List<&2, Char>
  for +top: Read.Top
  for +more: List<&2, Parse.Frame>
  for +h_0: {M4.over(fuel, 0n) == True{} : Bool}
  for +h: {M4.over(1n+fuel, left) == True{} : Bool}
  Goes(tree, fuel, left, at, count, buf, top, more)

def str_same.go(left, tree, fuel, ih, at, count, buf, top, more, h_0, h):
  match left:
    case 0n:
      ih(0n, at, Utf8.Whole{}, open(buf, top, more), h_0)
    case 1n+left:
      +left = left
      str_same.next(tree, fuel, ih, left, at, count, buf, top, more, h, U32.is_eq(M3.octet(tree, at), 34),
        U32.is_eq(M3.octet(tree, at), 92), U32.is_lt(M3.octet(tree, at), 32), U32.is_lt(M3.octet(tree, at), 128),
        {==}, {==}, {==}, {==},
        ih => str_same.go(left, tree, fuel, ih, U32.add(at, 1), 1n+count, buf, top, more, h_0,
          M4.over_less(1n+fuel, left, h)))

# the reader in a string, from where it stands
law str_same:
  for +tree: M3.Tree
  for +fuel: Nat
  for ih: M4.Agrees(tree, fuel)
  for +left: Nat
  for +at: U32
  for +buf: List<&2, Char>
  for +top: Read.Top
  for +more: List<&2, Parse.Frame>
  for +h: {M4.over(fuel, left) == True{} : Bool}
  for +h_0: {M4.over(fuel, 0n) == True{} : Bool}
  {Octets.run(fuel, Octets.str(Octets.run.str(1n+left, Octets.mark.str(Octets.peek(M3.held(tree), at)), at, 0n), buf,
    top, more)) == M4.said(M3.octets(tree, 1n+left, at), Utf8.Whole{}, open(buf, top, more)) : Maybe<&2, V.Json>}

# by the run of the string
def str_same(tree, fuel, ih, left, at, buf, top, more, h, h_0):
  %M3.peek_same(tree, at) :
    {Octets.run(fuel, Octets.str(Octets.run.str(1n+left, Octets.mark.str(_), at, 0n), buf, top, more)) ==
      M4.said(M3.octets(tree, 1n+left, at), Utf8.Whole{}, open(buf, top, more)) : Maybe<&2, V.Json>}
  str_same.go(1n+left, tree, fuel, ih, at, 0n, buf, top, more, h_0, h)
