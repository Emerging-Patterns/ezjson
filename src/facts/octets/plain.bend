# what a run of plain octets passes over, and what is copied of it
import Base
import ../../lex.bend as Lex
import ../../octets.bend as Octets
import ../words.bend as Words
import ./held.bend as Held
import ./fed.bend as M4

# the place `count` on
def on(count: Nat, +at: U32) -> U32:  # noqa: L001 only the lemmas read it
  match count:
    case 0n:
      at
    case 1n+count:
      on(count, U32.add(at, 1))

# the `count` octets from a place on, as characters
def chars(+tree: Held.Tree, count: Nat, +at: U32) -> String:  # noqa: L001 only the lemmas read it
  match count:
    case 0n:
      ""
    case 1n+count:
      SCon{Chr{Held.octet(tree, at)}, chars(tree, count, U32.add(at, 1))}

# whether every octet is a character of a string that stands for itself
def all(octets: List<&2, U32>) -> Bool:  # noqa: L001 only the lemmas read it
  match octets:
    case Nil{}:
      True{}
    case Con{+octet, rest}:
      Bool.and(Octets.plain(U32.is_eq(octet, 34), U32.is_eq(octet, 92), U32.is_lt(octet, 32), U32.is_lt(octet, 128)),
        all(rest))

# one more on the right of a sum is one more
law add_more:
  for count: Nat
  for +more: Nat
  {Nat.add(count, 1n+more) == 1n+Nat.add(count, more) : Nat}

# by the first number
def add_more(count, more):
  match count:
    case 0n:
      {==}
    case 1n+count:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(count, 1n+more), 1n+Nat.add(count, more), add_more(count, more))

# nothing on the right of a sum leaves the number
law add_none:
  for count: Nat
  {Nat.add(count, 0n) == count : Nat}

# by the number
def add_none(count):
  match count:
    case 0n:
      {==}
    case 1n+count:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(count, 0n), count, add_none(count))

# the octet that ended a run is the one at its place, when one is left
def Stop(rest: Nat, +tree: Held.Tree, +stop: U32, +octet: U32) -> Type:  # noqa: L001 only the lemmas read it
  match rest:
    case 0n:
      Unit
    case 1n+_:
      {octet == Held.octet(tree, stop) : U32}

# what is so of where a run from a place ended, with `count` before that place
def Ended(  # noqa: L001 only the lemmas read it
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  +count: Nat,
  ran: Octets.Ran
) -> Type:
  match ran:
    case Octets.Ran{after, +rest, +stop, +total, +octet}:
      &more: Nat ->
      {Nat.add(more, count) == total : Nat} &
      {Held.held(tree) == after : Array<U32>} &
      {Nat.add(more, rest) == left : Nat} &
      {on(more, at) == stop : U32} &
      {Held.octets(tree, left, at) ==
        List.append(&2, U32, Held.octets(tree, more, at), Held.octets(tree, rest, stop)) : List<&2, U32>} &
      {all(Held.octets(tree, more, at)) == True{} : Bool} &
      Stop(rest, tree, stop, octet)

# one plain octet before a run
law ended.more:
  for +tree: Held.Tree
  for +left: Nat
  for +at: U32
  for +count: Nat
  for +ok: {Octets.plain(U32.is_eq(Held.octet(tree, at), 34), U32.is_eq(Held.octet(tree, at), 92),
    U32.is_lt(Held.octet(tree, at), 32), U32.is_lt(Held.octet(tree, at), 128)) == True{} : Bool}
  for ran: Octets.Ran
  for fact: Ended(tree, left, U32.add(at, 1), 1n+count, ran)
  Ended(tree, 1n+left, at, count, ran)

# it is one more of those passed over
def ended.more(tree, left, at, count, ok, ran, fact):
  match ran:
    case Octets.Ran{after, +rest, +stop, +total, +octet}:
      (more, facts) = fact
      (e_total, f1) = facts
      (e_after, f2) = f1
      (e_left, f3) = f2
      (e_stop, f4) = f3
      (split, f5) = f4
      (plain, ends) = f5
      +more = more
      (1n+more,
        (Equal.trans(Nat, 1n+Nat.add(more, count), Nat.add(more, 1n+count), total,
          Equal.sym(Nat, Nat.add(more, 1n+count), 1n+Nat.add(more, count), add_more(more, count)), e_total),
        (e_after,
        (Equal.cong(Nat, Nat, n => 1n+n, Nat.add(more, rest), left, e_left),
        (e_stop,
        (Equal.cong(List<&2, U32>, List<&2, U32>, xs => Held.octet(tree, at) <> xs,
          Held.octets(tree, left, U32.add(at, 1)),
          List.append(&2, U32, Held.octets(tree, more, U32.add(at, 1)), Held.octets(tree, rest, stop)), split),
        (%Equal.sym(Bool, Octets.plain(U32.is_eq(Held.octet(tree, at), 34), U32.is_eq(Held.octet(tree, at), 92),
          U32.is_lt(Held.octet(tree, at), 32), U32.is_lt(Held.octet(tree, at), 128)), True{}, ok) :
            {Bool.and(_, all(Held.octets(tree, more, U32.add(at, 1)))) == True{} : Bool}
          plain,
        ends)))))))

# where a run ends, from an octet that is read
def Ends(+tree: Held.Tree, +left: Nat, +at: U32, +count: Nat) -> Type:  # noqa: L001 only the lemmas read it
  Ended(tree, left, at, count,
    Octets.run.str(left, Octets.mark.str((Held.held(tree), Held.octet(tree, at))), at, count))

# by whether the octet at the place is plain
law ends.next:
  for +tree: Held.Tree
  for +left: Nat
  for +at: U32
  for +count: Nat
  for ok: Bool
  for e: {Octets.plain(U32.is_eq(Held.octet(tree, at), 34), U32.is_eq(Held.octet(tree, at), 92),
    U32.is_lt(Held.octet(tree, at), 32), U32.is_lt(Held.octet(tree, at), 128)) == ok : Bool}
  for ih: Ends(tree, left, U32.add(at, 1), 1n+count)
  Ended(tree, 1n+left, at, count,
    Octets.run.str(1n+left, Octets.Mark{Held.held(tree), Held.octet(tree, at), ok}, at, count))

# it ends there, or goes on with the next
def ends.next(tree, left, at, count, ok, e, ih):
  match ok:
    case False{}:
      (0n, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))))
    case True{}:
      %Held.peek_same(tree, U32.add(at, 1)) :
        Ended(tree, 1n+left, at, count, Octets.run.str(left, Octets.mark.str(_), U32.add(at, 1), 1n+count))
      ended.more(tree, left, at, count, e,
        Octets.run.str(left, Octets.mark.str((Held.held(tree), Held.octet(tree, U32.add(at, 1)))), U32.add(at, 1),
          1n+count), ih)

# where every run ends
law ends:
  for left: Nat
  for +tree: Held.Tree
  for +at: U32
  for +count: Nat
  Ends(tree, left, at, count)

# by the octets left
def ends(left, tree, at, count):
  match left:
    case 0n:
      (0n, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))
    case 1n+(+left):
      ends.next(tree, left, at, count,
        Octets.plain(U32.is_eq(Held.octet(tree, at), 34), U32.is_eq(Held.octet(tree, at), 92),
          U32.is_lt(Held.octet(tree, at), 32), U32.is_lt(Held.octet(tree, at), 128)), {==},
        ends(left, tree, U32.add(at, 1), 1n+count))

# the characters before the place a run ended are those it passed over
law back_chars:
  for count: Nat
  for +tree: Held.Tree
  for +more: Nat
  for +at: U32
  for +out: String
  {Lex.text.go(Held.back(tree, Nat.add(count, more), on(count, at)), out) ==
    Lex.text.go(Held.back(tree, more, at), String.append(chars(tree, count, at), out)) : String}

# one place after another
def back_chars(count, tree, more, at, out):
  match count:
    case 0n:
      {==}
    case 1n+(+count):
      %add_more(count, more) :
        {Lex.text.go(Held.back(tree, _, on(count, U32.add(at, 1))), out) ==
          Lex.text.go(Held.back(tree, more, at),
            SCon{Chr{Held.octet(tree, at)}, String.append(chars(tree, count, U32.add(at, 1)), out)}) : String}
      %Equal.sym(String, Lex.text.go(Held.back(tree, Nat.add(count, 1n+more), on(count, U32.add(at, 1))), out),
        Lex.text.go(Held.back(tree, 1n+more, U32.add(at, 1)), String.append(chars(tree, count, U32.add(at, 1)), out)),
        back_chars(count, tree, 1n+more, U32.add(at, 1), out)) :
        {_ == Lex.text.go(Held.back(tree, more, at),
          SCon{Chr{Held.octet(tree, at)}, String.append(chars(tree, count, U32.add(at, 1)), out)}) : String}
      %Held.back_more(tree, more, at) :
        {Lex.text.go(_, String.append(chars(tree, count, U32.add(at, 1)), out)) ==
          Lex.text.go(Held.back(tree, more, at),
            SCon{Chr{Held.octet(tree, at)}, String.append(chars(tree, count, U32.add(at, 1)), out)}) : String}
      {==}

# nothing after a string leaves it as it is
law append_none:
  for txt: String
  {String.append(txt, "") == txt : String}

# by the characters
def append_none(txt):
  match txt:
    case SNil{}:
      {==}
    case SCon{+ch, +txt}:
      Equal.cong(String, String, s => SCon{ch, s}, String.append(txt, ""), txt, append_none(txt))

# so the copy of a run is its characters
law copied:
  for +tree: Held.Tree
  for +count: Nat
  for +at: U32
  {(Held.held(tree), chars(tree, count, at)) == Octets.copy(count, Held.held(tree), on(count, at)) :
    Array<U32> & String}

# by the characters before the place
def copied(tree, count, at):
  %M4.copy_same(tree, count, on(count, at)) :
    {(Held.held(tree), chars(tree, count, at)) == _ : Array<U32> & String}
  %add_none(count) :
    {(Held.held(tree), chars(tree, count, at)) == (Held.held(tree), Lex.text(Held.back(tree, _, on(count, at)))) :
      Array<U32> & String}
  %Equal.sym(String, Lex.text(Held.back(tree, Nat.add(count, 0n), on(count, at))),
    String.append(chars(tree, count, at), ""), back_chars(count, tree, 0n, at, "")) :
    {(Held.held(tree), chars(tree, count, at)) == (Held.held(tree), _) : Array<U32> & String}
  %Equal.sym(String, String.append(chars(tree, count, at), ""), chars(tree, count, at),
    append_none(chars(tree, count, at))) :
    {(Held.held(tree), chars(tree, count, at)) == (Held.held(tree), _) : Array<U32> & String}
  {==}

# what only False says
def Is(b: Bool) -> Type:  # noqa: L001 only the lemmas read it
  match b:
    case True{}:
      Unit
    case False{}:
      Empty

# a plain octet before plain ones: what each of its four tests gave
law split:
  for quote: Bool
  for back: Bool
  for ctrl: Bool
  for ascii: Bool
  for +rest: Bool
  for +e: {Bool.and(Octets.plain(quote, back, ctrl, ascii), rest) == True{} : Bool}
  {quote == False{} : Bool} & {back == False{} : Bool} & {ctrl == False{} : Bool} & {ascii == True{} : Bool} &
    {rest == True{} : Bool}

# only one way is True
def split(quote, back, ctrl, ascii, rest, e):
  match quote back ctrl ascii:
    case False{} False{} False{} True{}:
      ({==}, ({==}, ({==}, ({==}, e))))
    case True{} +b +c +a:
      Empty.absurd({True{} == False{} : Bool} & {b == False{} : Bool} &
        {c == False{} : Bool} & {a == True{} : Bool} &
        {rest == True{} : Bool},
        %Equal.sym(Bool, False{}, True{}, e) : Is(_)
        Unit{})
    case False{} True{} +c +a:
      Empty.absurd({False{} == False{} : Bool} & {True{} == False{} : Bool} &
        {c == False{} : Bool} & {a == True{} : Bool} &
        {rest == True{} : Bool},
        %Equal.sym(Bool, False{}, True{}, e) : Is(_)
        Unit{})
    case False{} False{} True{} +a:
      Empty.absurd({False{} == False{} : Bool} & {False{} == False{} : Bool} &
        {True{} == False{} : Bool} & {a == True{} : Bool} &
        {rest == True{} : Bool},
        %Equal.sym(Bool, False{}, True{}, e) : Is(_)
        Unit{})
    case False{} False{} False{} False{}:
      Empty.absurd({False{} == False{} : Bool} & {False{} == False{} : Bool} &
        {False{} == False{} : Bool} & {False{} == True{} : Bool} &
        {rest == True{} : Bool},
        %Equal.sym(Bool, False{}, True{}, e) : Is(_)
        Unit{})
