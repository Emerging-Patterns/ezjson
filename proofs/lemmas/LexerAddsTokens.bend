# the lexer adds tokens and never looks at those it has
import Base
import ../../src/lex.bend as Lex
import ./LexemeOrder.bend as M1

# a lexer's state with older tokens under its own
def under(lx: Lex.Lex, old: List<&2, Lex.Tok>) -> Lex.Lex:
  match lx:
    case Lex.Lex{mode, buf, toks}:
      Lex.Lex{mode, buf, List.append(&2, Lex.Tok, toks, old)}

# whether a state is one an escape's step ends in: no token, or the string's
# own as it closed
def plain(lx: Lex.Lex) -> Bool:
  match lx:
    case Lex.Lex{_, _, Nil{}}:
      True{}
    case Lex.Lex{Lex.Idle{}, Nil{}, Con{Lex.TStr{_}, Nil{}}}:
      True{}
    case _:
      False{}

# both: what a step gives over older tokens is what it gives over none, with
# those under it, and that is plain
def adds(got: Lex.Lex, own: Lex.Lex, old: List<&2, Lex.Tok>) -> Type:
  ({got == under(own, old) : Lex.Lex} & {plain(own) == True{} : Bool})

# an escape's character
law adds_put:
  for mb: Maybe<&2, Char>
  for buf: List<&2, Char>
  for old: List<&2, Lex.Tok>
  adds(Lex.escape.put(mb, buf, old), Lex.escape.put(mb, buf, []), old)

def adds_put(mb, buf, old):
  match mb:
    case Some{_ch}:
      ({==}, {==})
    case None{}:
      ({==}, {==})

# the character after a backslash
law adds_escape:
  for +ch: Char
  for is_u: Bool
  for buf: List<&2, Char>
  for old: List<&2, Lex.Tok>
  adds(Lex.escape.go(ch, buf, old, is_u), Lex.escape.go(ch, buf, [], is_u), old)

def adds_escape(ch, is_u, buf, old):
  match is_u:
    case True{}:
      ({==}, {==})
    case False{}:
      adds_put(Lex.unescape(ch), buf, old)

# a \u escape's code point
law adds_end:
  for cp: U32
  for key: Lex.Sur
  for buf: List<&2, Char>
  for old: List<&2, Lex.Tok>
  adds(Lex.unicode.end.go(cp, buf, old, key), Lex.unicode.end.go(cp, buf, [], key), old)

def adds_end(cp, key, buf, old):
  match key:
    case Lex.SOk{}:
      ({==}, {==})
    case Lex.SHi{}:
      ({==}, {==})
    case Lex.SLo{}:
      ({==}, {==})

# one more digit of it
law adds_digit:
  for left: Nat
  for +acc: U32
  for +dig: U32
  for buf: List<&2, Char>
  for old: List<&2, Lex.Tok>
  adds(Lex.unicode.put(left, acc, dig, buf, old), Lex.unicode.put(left, acc, dig, buf, []), old)

def adds_digit(left, acc, dig, buf, old):
  match left:
    case 0n:
      adds_end(U32.add(U32.mul(acc, 16), dig), Lex.unicode.sur(U32.add(U32.mul(acc, 16), dig)), buf, old)
    case 1n+_:
      ({==}, {==})

# one more character of it
law adds_uni:
  for left: Nat
  for +acc: U32
  for +ch: Char
  for ok: Bool
  for buf: List<&2, Char>
  for old: List<&2, Lex.Tok>
  adds(Lex.unicode.go(left, acc, ch, buf, old, ok), Lex.unicode.go(left, acc, ch, buf, [], ok), old)

def adds_uni(left, acc, ch, ok, buf, old):
  match ok:
    case True{}:
      adds_digit(left, acc, Lex.hex(ch), buf, old)
    case False{}:
      ({==}, {==})

# the code point after a high surrogate
law adds_low_end:
  for lo: U32
  for hi: U32
  for key: Lex.Sur
  for buf: List<&2, Char>
  for old: List<&2, Lex.Tok>
  adds(Lex.unicode.low.end.go(lo, hi, buf, old, key), Lex.unicode.low.end.go(lo, hi, buf, [], key), old)

def adds_low_end(lo, hi, key, buf, old):
  match key:
    case Lex.SOk{}:
      ({==}, {==})
    case Lex.SHi{}:
      ({==}, {==})
    case Lex.SLo{}:
      ({==}, {==})

# one more digit of it
law adds_low_digit:
  for left: Nat
  for +acc: U32
  for +hi: U32
  for +dig: U32
  for buf: List<&2, Char>
  for old: List<&2, Lex.Tok>
  adds(Lex.unicode.low.put(left, acc, hi, dig, buf, old), Lex.unicode.low.put(left, acc, hi, dig, buf, []), old)

def adds_low_digit(left, acc, hi, dig, buf, old):
  match left:
    case 0n:
      adds_low_end(U32.add(U32.mul(acc, 16), dig), hi, Lex.unicode.sur(U32.add(U32.mul(acc, 16), dig)), buf, old)
    case 1n+_:
      ({==}, {==})

# one more character of it
law adds_low:
  for left: Nat
  for +acc: U32
  for +hi: U32
  for +ch: Char
  for ok: Bool
  for buf: List<&2, Char>
  for old: List<&2, Lex.Tok>
  adds(Lex.unicode.low.go(left, acc, hi, ch, buf, old, ok), Lex.unicode.low.go(left, acc, hi, ch, buf, [], ok), old)

def adds_low(left, acc, hi, ch, ok, buf, old):
  match ok:
    case True{}:
      adds_low_digit(left, acc, hi, Lex.hex(ch), buf, old)
    case False{}:
      ({==}, {==})

# a character of a string
law adds_char:
  for ch: Char
  for ctrl: Bool
  for buf: List<&2, Char>
  for old: List<&2, Lex.Tok>
  adds(Lex.step.str.go(ch, buf, old, ctrl), Lex.step.str.go(ch, buf, [], ctrl), old)

def adds_char(ch, ctrl, buf, old):
  match ctrl:
    case True{}:
      ({==}, {==})
    case False{}:
      ({==}, {==})

# the character after a high surrogate and a backslash
law adds_hiesc:
  for +ch: Char
  for +hi: U32
  for is_u: Bool
  for buf: List<&2, Char>
  for old: List<&2, Lex.Tok>
  adds(Lex.step.hiesc.go(ch, hi, buf, old, is_u), Lex.step.hiesc.go(ch, hi, buf, [], is_u), old)

def adds_hiesc(ch, hi, is_u, buf, old):
  match is_u:
    case True{}:
      ({==}, {==})
    case False{}:
      adds_put(Lex.unescape(ch), Lex.unicode.lone() <> buf, old)

# the character after a high surrogate
law adds_hi:
  for cls: Lex.Class
  for +ch: Char
  for +hi: U32
  for buf: List<&2, Char>
  for old: List<&2, Lex.Tok>
  adds(Lex.step(Lex.Hi{hi}, cls, ch, buf, old), Lex.step(Lex.Hi{hi}, cls, ch, buf, []), old)

def adds_hi(cls, ch, hi, buf, old):
  match cls:
    case Lex.CPunct{_tok}:
      adds_char(ch, U32.is_lt(Char.to_u32(ch), 32), Lex.unicode.lone() <> buf, old)
    case Lex.CQuote{}:
      ({==}, {==})
    case Lex.CBack{}:
      ({==}, {==})
    case Lex.CSpace{}:
      adds_char(ch, U32.is_lt(Char.to_u32(ch), 32), Lex.unicode.lone() <> buf, old)
    case Lex.COther{}:
      adds_char(ch, U32.is_lt(Char.to_u32(ch), 32), Lex.unicode.lone() <> buf, old)

# the modes of an escape, and of what waits for one
def escaping(mode: Lex.Mode) -> Bool:
  match mode:
    case Lex.Esc{}:
      True{}
    case Lex.Uni{_, _}:
      True{}
    case Lex.Hi{_}:
      True{}
    case Lex.HiEsc{_}:
      True{}
    case Lex.Lo{_, _, _}:
      True{}
    case _:
      False{}

# False is never True, for what a step adds
law not_escaping:
  for got: Lex.Lex
  for own: Lex.Lex
  for old: List<&2, Lex.Tok>
  for h: {False{} == True{} : Bool}
  adds(got, own, old)

def not_escaping(got, own, old, h):
  Empty.absurd(adds(got, own, old), M1.false_true(h))

# a character in an escape
law adds_escaping:
  for mode: Lex.Mode
  for h_e: {escaping(mode) == True{} : Bool}
  for +ch: Char
  for +buf: List<&2, Char>
  for +old: List<&2, Lex.Tok>
  adds(Lex.feed(ch, Lex.Lex{mode, buf, old}), Lex.feed(ch, Lex.Lex{mode, buf, []}), old)

def adds_escaping(mode, h_e, ch, buf, old):
  match mode:
    case Lex.Idle{}:
      not_escaping(Lex.feed(ch, Lex.Lex{Lex.Idle{}, buf, old}), Lex.feed(ch, Lex.Lex{Lex.Idle{}, buf, []}), old, h_e)
    case Lex.Word{}:
      not_escaping(Lex.feed(ch, Lex.Lex{Lex.Word{}, buf, old}), Lex.feed(ch, Lex.Lex{Lex.Word{}, buf, []}), old, h_e)
    case Lex.Str{}:
      not_escaping(Lex.feed(ch, Lex.Lex{Lex.Str{}, buf, old}), Lex.feed(ch, Lex.Lex{Lex.Str{}, buf, []}), old, h_e)
    case Lex.Bad{}:
      not_escaping(Lex.feed(ch, Lex.Lex{Lex.Bad{}, buf, old}), Lex.feed(ch, Lex.Lex{Lex.Bad{}, buf, []}), old, h_e)
    case Lex.Esc{}:
      adds_escape(ch, U32.is_eq(Char.to_u32(ch), 117), buf, old)
    case Lex.Uni{left, +acc}:
      adds_uni(left, acc, ch, Lex.hex.ok(Char.to_u32(ch)), buf, old)
    case Lex.Hi{+hi}:
      adds_hi(Lex.classify(ch), ch, hi, buf, old)
    case Lex.HiEsc{+hi}:
      adds_hiesc(ch, hi, U32.is_eq(Char.to_u32(ch), 117), buf, old)
    case Lex.Lo{left, +acc, +hi}:
      adds_low(left, acc, hi, ch, Lex.hex.ok(Char.to_u32(ch)), buf, old)


# the first half of what a step adds
law same_of:
  for -got: Lex.Lex
  for -own: Lex.Lex
  for -old: List<&2, Lex.Tok>
  for both: adds(got, own, old)
  {got == under(own, old) : Lex.Lex}

def same_of(_got, _own, _old, both):
  (same, _plain) = both
  same

# a character between tokens
law under_idle:
  for cls: Lex.Class
  for ch: Char
  for buf: List<&2, Char>
  for old: List<&2, Lex.Tok>
  {Lex.step(Lex.Idle{}, cls, ch, buf, old) == under(Lex.step(Lex.Idle{}, cls, ch, buf, []), old) : Lex.Lex}

def under_idle(cls, _ch, _buf, _old):
  match cls:
    case Lex.CPunct{_tok}:
      {==}
    case Lex.CQuote{}:
      {==}
    case Lex.CBack{}:
      {==}
    case Lex.CSpace{}:
      {==}
    case Lex.COther{}:
      {==}

# a character in a word
law under_word:
  for cls: Lex.Class
  for ch: Char
  for buf: List<&2, Char>
  for old: List<&2, Lex.Tok>
  {Lex.step(Lex.Word{}, cls, ch, buf, old) == under(Lex.step(Lex.Word{}, cls, ch, buf, []), old) : Lex.Lex}

def under_word(cls, _ch, _buf, _old):
  match cls:
    case Lex.CPunct{_tok}:
      {==}
    case Lex.CQuote{}:
      {==}
    case Lex.CBack{}:
      {==}
    case Lex.CSpace{}:
      {==}
    case Lex.COther{}:
      {==}

# a character in a string
law under_str:
  for cls: Lex.Class
  for +ch: Char
  for +buf: List<&2, Char>
  for +old: List<&2, Lex.Tok>
  {Lex.step(Lex.Str{}, cls, ch, buf, old) == under(Lex.step(Lex.Str{}, cls, ch, buf, []), old) : Lex.Lex}

def under_str(cls, ch, buf, old):
  match cls:
    case Lex.CPunct{_tok}:
      same_of(Lex.step.str.go(ch, buf, old, U32.is_lt(Char.to_u32(ch), 32)), Lex.step.str.go(ch, buf, [], U32.is_lt(
        Char.to_u32(ch), 32)), old, adds_char(ch, U32.is_lt(Char.to_u32(ch), 32), buf, old))
    case Lex.CQuote{}:
      {==}
    case Lex.CBack{}:
      {==}
    case Lex.CSpace{}:
      same_of(Lex.step.str.go(ch, buf, old, U32.is_lt(Char.to_u32(ch), 32)), Lex.step.str.go(ch, buf, [], U32.is_lt(
        Char.to_u32(ch), 32)), old, adds_char(ch, U32.is_lt(Char.to_u32(ch), 32), buf, old))
    case Lex.COther{}:
      same_of(Lex.step.str.go(ch, buf, old, U32.is_lt(Char.to_u32(ch), 32)), Lex.step.str.go(ch, buf, [], U32.is_lt(
        Char.to_u32(ch), 32)), old, adds_char(ch, U32.is_lt(Char.to_u32(ch), 32), buf, old))

# a character anywhere: what it gives over older tokens is what it gives over
# none, with those under it
law under_feed:
  for mode: Lex.Mode
  for +ch: Char
  for +buf: List<&2, Char>
  for +old: List<&2, Lex.Tok>
  {Lex.feed(ch, Lex.Lex{mode, buf, old}) == under(Lex.feed(ch, Lex.Lex{mode, buf, []}), old) : Lex.Lex}

def under_feed(mode, ch, buf, old):
  match mode:
    case Lex.Idle{}:
      under_idle(Lex.classify(ch), ch, buf, old)
    case Lex.Word{}:
      under_word(Lex.classify(ch), ch, buf, old)
    case Lex.Str{}:
      under_str(Lex.classify(ch), ch, buf, old)
    case Lex.Esc{}:
      same_of(Lex.feed(ch, Lex.Lex{Lex.Esc{}, buf, old}), Lex.feed(ch, Lex.Lex{Lex.Esc{}, buf, []}), old,
        adds_escaping(Lex.Esc{},
        {==}, ch, buf, old))
    case Lex.Uni{+left, +acc}:
      same_of(Lex.feed(ch, Lex.Lex{Lex.Uni{left, acc}, buf, old}), Lex.feed(ch, Lex.Lex{Lex.Uni{left, acc}, buf, []}),
        old, adds_escaping(Lex.Uni{left, acc},
        {==}, ch, buf, old))
    case Lex.Hi{+hi}:
      same_of(Lex.feed(ch, Lex.Lex{Lex.Hi{hi}, buf, old}), Lex.feed(ch, Lex.Lex{Lex.Hi{hi}, buf, []}), old,
        adds_escaping(Lex.Hi{hi},
        {==}, ch, buf, old))
    case Lex.HiEsc{+hi}:
      same_of(Lex.feed(ch, Lex.Lex{Lex.HiEsc{hi}, buf, old}), Lex.feed(ch, Lex.Lex{Lex.HiEsc{hi}, buf, []}), old,
        adds_escaping(Lex.HiEsc{hi},
        {==}, ch, buf, old))
    case Lex.Lo{+left, +acc, +hi}:
      same_of(Lex.feed(ch, Lex.Lex{Lex.Lo{left, acc, hi}, buf, old}),
        Lex.feed(ch, Lex.Lex{Lex.Lo{left, acc, hi}, buf, []}), old, adds_escaping(Lex.Lo{left, acc, hi},
        {==}, ch, buf, old))
    case Lex.Bad{}:
      {==}
