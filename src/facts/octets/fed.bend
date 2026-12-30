# the octet reader's steps against the reader's own on the text of the octets
import Base
import ../../value.bend as V
import ../../lex.bend as Lex
import ../../parse.bend as Parse
import ../../read.bend as Read
import ../../utf8.bend as Utf8
import ../../octets.bend as Octets
import ./held.bend as M3

# whether there is more fuel than octets
def over(fuel: Nat, left: Nat) -> Bool:  # noqa: L001 only the lemmas read it
  match fuel left:
    case 0n _:
      False{}
    case 1n+_ 0n:
      True{}
    case 1n+fuel 1n+left:
      over(fuel, left)

# there is for one octet fewer
law over_less:
  for fuel: Nat
  for left: Nat
  for h: {over(fuel, 1n+left) == True{} : Bool}
  {over(fuel, left) == True{} : Bool}

# by both numbers
def over_less(fuel, left, h):
  match fuel left:
    case 0n _:
      h
    case 1n+_ 0n:
      {==}
    case 1n+fuel 1n+left:
      over_less(fuel, left, h)

# the reader on the text of octets, from where the decoding and it stand
def said(  # noqa: L001
  octets: List<&2, U32>,
  utf: Utf8.Utf,
  rd: Read.Read
) -> Maybe<&2, V.Json>:
  Read.run(Utf8.text.go(octets, utf), rd)

# with this much fuel the octet reader agrees, from anywhere
def Agrees(+tree: M3.Tree, +fuel: Nat) -> Type:  # noqa: L001 only the lemmas read it
  @left: Nat -> @at: U32 -> @utf: Utf8.Utf -> @rd: Read.Read -> @h: {over(fuel, left) == True{} : Bool} ->
    {Octets.run(fuel, Octets.Here{M3.held(tree), left, at, utf, rd}) == said(M3.octets(tree, left, at), utf, rd) :
      Maybe<&2, V.Json>}

# characters in front of a text are read first
law run_feed:
  for chars: String
  for -txt: String
  for +rd: Read.Read
  {Read.run(txt, Octets.feed(chars, rd)) == Read.run(chars ++ txt, rd) : Maybe<&2, V.Json>}

# by the characters
def run_feed(chars, txt, rd):
  match chars:
    case SNil{}:
      {==}
    case SCon{+ch, chars}:
      run_feed(chars, txt, Read.feed(ch, rd))

# a rejected text stays rejected
law run_bad:
  for txt: String
  for buf: List<&2, Char>
  for top: Read.Top
  for more: List<&2, Parse.Frame>
  {Read.run(txt, Read.Read{Lex.Bad{}, buf, top, more}) == None{} : Maybe<&2, V.Json>}

# by the text
def run_bad(txt, buf, top, more):
  match txt:
    case SNil{}:
      {==}
    case SCon{Chr{_}, txt}:
      run_bad(txt, [], Read.Start{}, [])

# between tokens nothing is kept of the last one
law run_idle:
  for txt: String
  for buf: List<&2, Char>
  for +top: Read.Top
  for +more: List<&2, Parse.Frame>
  {Read.run(txt, Read.idle(top, more)) == Read.run(txt, Read.Read{Lex.Idle{}, buf, top, more}) : Maybe<&2, V.Json>}

# by the text
def run_idle(txt, buf, top, more):
  match txt:
    case SNil{}:
      {==}
    case SCon{Chr{_}, _}:
      {==}

# one octet, once it is decoded
law one_fed:
  for +tree: M3.Tree
  for +fuel: Nat
  for ih: Agrees(tree, fuel)
  for step: Utf8.Step
  for +left: Nat
  for +at: U32
  for +rd: Read.Read
  for h: {over(fuel, left) == True{} : Bool}
  {Octets.run(fuel, Octets.one.fed(step, M3.held(tree), left, at, rd)) ==
    Read.run(Utf8.text.on(step, utf => Utf8.text.go(M3.octets(tree, left, at), utf)), rd) : Maybe<&2, V.Json>}

# the characters the step gives are fed first, then those of the octets after it
def one_fed(tree, fuel, ih, step, left, at, rd, h):
  match step:
    case Utf8.Step{+chars, +utf}:
      Equal.trans(Maybe<&2, V.Json>,
        Octets.run(fuel, Octets.Here{M3.held(tree), left, at, utf, Octets.feed(chars, rd)}),
        said(M3.octets(tree, left, at), utf, Octets.feed(chars, rd)),
        Read.run(chars ++ Utf8.text.go(M3.octets(tree, left, at), utf), rd),
        ih(left, at, utf, Octets.feed(chars, rd), h),
        run_feed(chars, Utf8.text.go(M3.octets(tree, left, at), utf), rd))

# one octet
law one_same:
  for +tree: M3.Tree
  for +fuel: Nat
  for ih: Agrees(tree, fuel)
  for +octet: U32
  for +left: Nat
  for +at: U32
  for +utf: Utf8.Utf
  for +rd: Read.Read
  for h: {over(fuel, left) == True{} : Bool}
  {Octets.run(fuel, Octets.one((M3.held(tree), octet), left, at, utf, rd)) ==
    said(octet <> M3.octets(tree, left, U32.add(at, 1)), utf, rd) : Maybe<&2, V.Json>}

# by the step the decoder takes
def one_same(tree, fuel, ih, octet, left, at, utf, rd, h):
  one_fed(tree, fuel, ih, Utf8.step(utf, octet), left, U32.add(at, 1), rd, h)

# --- copies ---

# the copy is the characters before the place, in order
law copy_same.go:
  for +tree: M3.Tree
  for count: Nat
  for +at: U32
  for +out: String
  {(M3.held(tree), Lex.text.go(M3.back(tree, count, at), out)) ==
    Octets.copy.go(count, Octets.peek(M3.held(tree), U32.sub(at, 1)), U32.sub(at, 1), out) : Array<U32> & String}

def copy_same.go(tree, count, at, out):
  match count:
    case 0n:
      %M3.peek_same(tree, U32.sub(at, 1)) :
        {(M3.held(tree), out) == Octets.copy.go(0n, _, U32.sub(at, 1), out) : Array<U32> & String}
      {==}
    case 1n+count:
      %M3.peek_same(tree, U32.sub(at, 1)) :
        {(M3.held(tree), Lex.text.go(M3.back(tree, 1n+count, at), out)) ==
          Octets.copy.go(1n+count, _, U32.sub(at, 1), out) : Array<U32> & String}
      copy_same.go(tree, count, U32.sub(at, 1), SCon{Chr{M3.octet(tree, U32.sub(at, 1))}, out})

# a copy is the characters before the place, in their order
law copy_same:
  for +tree: M3.Tree
  for count: Nat
  for +at: U32
  {(M3.held(tree), Lex.text(M3.back(tree, count, at))) == Octets.copy(count, M3.held(tree), at) : Array<U32> & String}

# from no characters kept
def copy_same(tree, count, at):
  copy_same.go(tree, count, at, "")

# two lists of characters as one
def join(xs: List<&2, Char>, ys: List<&2, Char>) -> List<&2, Char>:  # noqa: L001 only the lemmas read it
  match xs:
    case Nil{}:
      ys
    case Con{x, xs}:
      x <> join(xs, ys)

# nothing joined on the right leaves a list as it is
law join_nil:
  for xs: List<&2, Char>
  {join(xs, []) == xs : List<&2, Char>}

# by the list
def join_nil(xs):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +xs}:
      Equal.cong(List<&2, Char>, List<&2, Char>, zs => x <> zs, join(xs, []), xs, join_nil(xs))

# a text made of characters kept last first goes back onto such a list as they
# were
law onto_text.go:
  for xs: List<&2, Char>
  for +out: String
  for +buf: List<&2, Char>
  {Octets.onto(Lex.text.go(xs, out), buf) == Octets.onto(out, join(xs, buf)) : List<&2, Char>}

def onto_text.go(xs, out, buf):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, xs}:
      onto_text.go(xs, SCon{x, out}, buf)

# a text of characters kept goes onto others as the list does
law onto_text:
  for xs: List<&2, Char>
  for +buf: List<&2, Char>
  {Octets.onto(Lex.text(xs), buf) == join(xs, buf) : List<&2, Char>}

# by what it does from an empty text
def onto_text(xs, buf):
  onto_text.go(xs, "", buf)
