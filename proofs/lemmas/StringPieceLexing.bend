# well spelled string pieces, read by the lexer inside a string
import Base
import ../../src/lex.bend as Lex
import ../../laws/defs/CursorAndNumberRules.bend as D1
import ../../laws/defs/GrammarDerivations.bend as D2
import ./CharacterScan.bend as M1
import ./LexemeOrder.bend as M2
import ./StringTokens.bend as M3

# laws/NamesCompareDecoded.bend: names compare decoded

# an and with True on the right
law and_t:
  for aa: Bool
  for h: {aa == True{} : Bool}
  {Bool.and(aa, True{}) == True{} : Bool}

def and_t(aa, h):
  match aa:
    case True{}:
      {==}
    case False{}:
      M2.no({Bool.and(False{}, True{}) == True{} : Bool}, h)

# a Maybe that holds a character holds the one some_or reads
law some_is:
  for mb: Maybe<&2, Char>
  for +dflt: Char
  for h: {D2.has_char(mb) == True{} : Bool}
  {mb == Some{D2.some_or(mb, dflt)} : Maybe<&2, Char>}

def some_is(mb, dflt, h):
  match mb:
    case None{}:
      M2.no({None{} == Some{D2.some_or(None{}, dflt)} : Maybe<&2, Char>}, h)
    case Some{_ch}:
      {==}

# characters read one after the other
def run_four(
  +aa: Char,
  +bb: Char,
  +cc: Char,
  +dd: Char,
  +rest: String,
  +st: Lex.Lex
) -> {Lex.run(String.to_list(SCon{aa, SCon{bb, SCon{cc, SCon{dd, rest}}}}), st)
  == Lex.run(String.to_list(rest), Lex.feed(dd, Lex.feed(cc, Lex.feed(bb, Lex.feed(aa, st))))) : Lex.Lex}:
  {==}

# the \u that starts an escape in a string
def run_u(
  +rest: String,
  +bf: List<&2, Char>
) -> {Lex.run(String.to_list(SCon{'\\', SCon{'u', rest}}), Lex.Lex{Lex.Str{}, bf, []})
  == Lex.run(String.to_list(rest), Lex.Lex{Lex.Uni{3n, 0}, bf, []}) : Lex.Lex}:
  {==}

# the \u that starts the escape after a high surrogate's
def run_low_u(
  +rest: String,
  +hi: U32,
  +bf: List<&2, Char>
) -> {Lex.run(String.to_list(SCon{'\\', SCon{'u', rest}}), Lex.Lex{Lex.Hi{hi}, bf, []})
  == Lex.run(String.to_list(rest), Lex.Lex{Lex.Lo{3n, 0, hi}, bf, []}) : Lex.Lex}:
  {==}

# the end of a \u escape, its kind of code point named
def uni_end(
  +cp: U32,
  +key: Lex.Sur,
  ek: {Lex.unicode.sur(cp) == key : Lex.Sur},
  +rest: String,
  +bf: List<&2, Char>
) -> {Lex.run(String.to_list(rest), Lex.unicode.end(cp, bf, []))
  == Lex.run(String.to_list(rest), Lex.unicode.end.go(cp, bf, [], key)) : Lex.Lex}:
  Equal.cong(Lex.Sur, Lex.Lex, zz => Lex.run(String.to_list(rest), Lex.unicode.end.go(cp, bf, [], zz)),
    Lex.unicode.sur(cp), key, ek)

# the end of a surrogate pair
def low_end(
  +lo: U32,
  +hi: U32,
  h: {D2.lo_sur(lo) == True{} : Bool},
  +bf: List<&2, Char>
) -> {Lex.run(String.to_list(""), Lex.unicode.low.end(lo, hi, bf, []))
  == Lex.Lex{Lex.Str{}, Chr{D1.pair(hi, lo)} <> bf, []} : Lex.Lex}:
  Equal.cong(Lex.Sur, Lex.Lex, zz => Lex.unicode.low.end.go(lo, hi, bf, [], zz), Lex.unicode.sur(lo), Lex.SLo{},
    M1.sur_lo(lo, h))

# the four hex digits of a \u escape, by the kind of code point they spell
def uni_run(
  +aa: Char,
  +bb: Char,
  +cc: Char,
  +dd: Char,
  +h: {M1.quad(aa, bb, cc, dd) == True{} : Bool},
  +key: Lex.Sur,
  ek: {Lex.unicode.sur(D2.hex4(aa, bb, cc, dd)) == key : Lex.Sur},
  +rest: String,
  +bf: List<&2, Char>
) -> {Lex.run(String.to_list(SCon{aa, SCon{bb, SCon{cc, SCon{dd, rest}}}}), Lex.Lex{Lex.Uni{3n, 0}, bf, []})
  == Lex.run(String.to_list(rest), Lex.unicode.end.go(D2.hex4(aa, bb, cc, dd), bf, [], key)) : Lex.Lex}:
  +cp = {D2.hex4(aa, bb, cc, dd) : U32}
  +in = {Lex.feed(dd, Lex.feed(cc, Lex.feed(bb, Lex.feed(aa, Lex.Lex{Lex.Uni{3n, 0}, bf, []})))) : Lex.Lex}
  +text = {SCon{aa, SCon{bb, SCon{cc, SCon{dd, rest}}}} : String}
  Equal.trans(Lex.Lex, Lex.run(String.to_list(text), Lex.Lex{Lex.Uni{3n, 0}, bf, []}), Lex.run(String.to_list(rest),
    in),
    Lex.run(String.to_list(rest), Lex.unicode.end.go(cp, bf, [], key)),
    run_four(aa, bb, cc, dd, rest, Lex.Lex{Lex.Uni{3n, 0}, bf, []}),
    Equal.trans(Lex.Lex, Lex.run(String.to_list(rest), in), Lex.run(String.to_list(rest), Lex.unicode.end(cp, bf, [])),
      Lex.run(String.to_list(rest), Lex.unicode.end.go(cp, bf, [], key)),
      Equal.cong(Lex.Lex, Lex.Lex, zz => Lex.run(String.to_list(rest), zz), in, Lex.unicode.end(cp, bf, []),
        M1.u4_feed(aa, bb, cc, dd, bf, M1.quad_1(aa, bb, cc, dd, h), M1.quad_2(aa, bb, cc, dd, h),
          M1.quad_3(aa, bb, cc, dd, h), M1.quad_4(aa, bb, cc, dd, h))), uni_end(cp, key, ek, rest, bf)))

# the four hex digits of a low surrogate's
def low_run(
  +aa: Char,
  +bb: Char,
  +cc: Char,
  +dd: Char,
  +h: {M1.quad(aa, bb, cc, dd) == True{} : Bool},
  +hi: U32,
  h_lo: {D2.lo_sur(D2.hex4(aa, bb, cc, dd)) == True{} : Bool},
  +bf: List<&2, Char>
) -> {Lex.run(String.to_list(SCon{aa, SCon{bb, SCon{cc, SCon{dd, ""}}}}), Lex.Lex{Lex.Lo{3n, 0, hi}, bf, []})
  == Lex.Lex{Lex.Str{}, Chr{D1.pair(hi, D2.hex4(aa, bb, cc, dd))} <> bf, []} : Lex.Lex}:
  +cp = {D2.hex4(aa, bb, cc, dd) : U32}
  +st = {Lex.Lex{Lex.Lo{3n, 0, hi}, bf, []} : Lex.Lex}
  +in = {Lex.feed(dd, Lex.feed(cc, Lex.feed(bb, Lex.feed(aa, st)))) : Lex.Lex}
  +out = {Lex.Lex{Lex.Str{}, Chr{D1.pair(hi, cp)} <> bf, []} : Lex.Lex}
  Equal.trans(Lex.Lex, Lex.run(String.to_list(SCon{aa, SCon{bb, SCon{cc, SCon{dd, ""}}}}), st),
    Lex.run(String.to_list(""), in), out, run_four(aa, bb, cc, dd, "", st),
    Equal.trans(Lex.Lex, Lex.run(String.to_list(""), in),
      Lex.run(String.to_list(""), Lex.unicode.low.end(cp, hi, bf, [])), out,
      Equal.cong(Lex.Lex, Lex.Lex, zz => Lex.run(String.to_list(""), zz), in, Lex.unicode.low.end(cp, hi, bf, []),
        M1.l4_feed(aa, bb, cc, dd, hi, bf, M1.quad_1(aa, bb, cc, dd, h), M1.quad_2(aa, bb, cc, dd, h),
          M1.quad_3(aa, bb, cc, dd, h), M1.quad_4(aa, bb, cc, dd, h))), low_end(cp, hi, h_lo, bf)))

# a \u escape adds its character if what follows the \u does
def u_piece(
  +pc: D2.Piece,
  +rest: String,
  et: {SCon{'\\', SCon{'u', rest}} == D2.piece.text(pc) : String},
  +ch: Char,
  ec: {ch == D2.piece.char(pc) : Char},
  +bf: List<&2, Char>,
  er: {Lex.run(String.to_list(rest), Lex.Lex{Lex.Uni{3n, 0}, bf, []}) == Lex.Lex{Lex.Str{}, ch <> bf, []} : Lex.Lex}
) -> {Lex.run(String.to_list(D2.piece.text(pc)), Lex.Lex{Lex.Str{}, bf, []})
  == Lex.Lex{Lex.Str{}, D2.piece.char(pc) <> bf, []} : Lex.Lex}:
  %et : {Lex.run(String.to_list(_), Lex.Lex{Lex.Str{}, bf, []})
    == Lex.Lex{Lex.Str{}, D2.piece.char(pc) <> bf, []} : Lex.Lex}
  %ec : {Lex.run(String.to_list(SCon{'\\', SCon{'u', rest}}), Lex.Lex{Lex.Str{}, bf, []})
    == Lex.Lex{Lex.Str{}, _ <> bf, []} : Lex.Lex}
  Equal.trans(Lex.Lex, Lex.run(String.to_list(SCon{'\\', SCon{'u', rest}}), Lex.Lex{Lex.Str{}, bf, []}),
    Lex.run(String.to_list(rest), Lex.Lex{Lex.Uni{3n, 0}, bf, []}), Lex.Lex{Lex.Str{}, ch <> bf, []}, run_u(rest, bf),
      er)

# the first of a pair of surrogates is a high one
def surs_hi(
  +hi: U32,
  +lo: U32,
  h: {M1.surs(hi, lo) == True{} : Bool}
) -> {D2.in_hi(hi) == True{} : Bool}:
  M2.and_left(D2.in_hi(hi), D2.lo_sur(lo), h)

# the second is a low one
def surs_lo(
  +hi: U32,
  +lo: U32,
  h: {M1.surs(hi, lo) == True{} : Bool}
) -> {D2.lo_sur(lo) == True{} : Bool}:
  M2.and_right(D2.in_hi(hi), D2.lo_sur(lo), h)

# one well spelled piece, read inside a string
law piece_lex:
  for pc: D2.Piece
  for +h: {D2.piece.ok(pc) == True{} : Bool}
  for +bf: List<&2, Char>
  {Lex.run(String.to_list(D2.piece.text(pc)), Lex.Lex{Lex.Str{}, bf, []}) == Lex.Lex{Lex.Str{},
    D2.piece.char(pc) <> bf, []} : Lex.Lex}

def piece_lex(pc, h, bf):
  match pc:
    case D2.PRaw{+ch}:
      M3.lex_raw([ch], and_t(D1.raw_char(ch), h), bf, [])
    case D2.PEsc{ch}:
      match ch:
        case Chr{+uu}:
          M1.esc_to(U32.is_eq(uu, 117), uu, D2.some_or(D2.unesc(Chr{uu}), Chr{uu}), bf, {==},
            some_is(D2.unesc(Chr{uu}), Chr{uu}, h))
    case D2.PU{+aa, +bb, +cc, +dd}:
      +cp = {D2.hex4(aa, bb, cc, dd) : U32}
      +q = {M1.quad(aa, bb, cc, dd) : Bool}
      +hp = {M1.pu_ok(aa, bb, cc, dd, h) : {Bool.and(q, D2.non_sur(cp)) == True{} : Bool}}
      u_piece(D2.PU{aa, bb, cc, dd}, SCon{aa, SCon{bb, SCon{cc, SCon{dd, ""}}}}, {==}, Chr{cp}, {==}, bf,
        uni_run(aa, bb, cc, dd, M2.and_left(q, D2.non_sur(cp), hp), Lex.SOk{},
          M1.sur_ok(cp, M2.and_right(q, D2.non_sur(cp), hp)), "", bf))
    case D2.PPair{+h1, +h2, +h3, +h4, +l1, +l2, +l3, +l4}:
      +hi = {D2.hex4(h1, h2, h3, h4) : U32}
      +lo = {D2.hex4(l1, l2, l3, l4) : U32}
      +q1 = {M1.quad(h1, h2, h3, h4) : Bool}
      +q2 = {M1.quad(l1, l2, l3, l4) : Bool}
      +more = {Bool.and(q2, M1.surs(hi, lo)) : Bool}
      +hp = {M1.pp_ok(h1, h2, h3, h4, l1, l2, l3, l4, h) : {Bool.and(q1, more) == True{} : Bool}}
      +hm = {M2.and_right(q1, more, hp) : {Bool.and(q2, M1.surs(hi, lo)) == True{} : Bool}}
      +hs = {M2.and_right(q2, M1.surs(hi, lo), hm) : {M1.surs(hi, lo) == True{} : Bool}}
      +low = {SCon{l1, SCon{l2, SCon{l3, SCon{l4, ""}}}} : String}
      +next = {SCon{'\\', SCon{'u', low}} : String}
      +text = {SCon{h1, SCon{h2, SCon{h3, SCon{h4, next}}}} : String}
      +at_hi = {Lex.unicode.end.go(hi, bf, [], Lex.SHi{}) : Lex.Lex}
      +at_lo = {Lex.Lex{Lex.Lo{3n, 0, hi}, bf, []} : Lex.Lex}
      +out = {Lex.Lex{Lex.Str{}, Chr{D1.pair(hi, lo)} <> bf, []} : Lex.Lex}
      u_piece(D2.PPair{h1, h2, h3, h4, l1, l2, l3, l4}, text, {==}, Chr{D1.pair(hi, lo)}, {==}, bf,
        Equal.trans(Lex.Lex, Lex.run(String.to_list(text), Lex.Lex{Lex.Uni{3n, 0}, bf, []}),
          Lex.run(String.to_list(next), at_hi), out,
          uni_run(h1, h2, h3, h4, M2.and_left(q1, more, hp), Lex.SHi{},
            M1.sur_hi(hi, surs_hi(hi, lo, hs)), next, bf),
          Equal.trans(Lex.Lex, Lex.run(String.to_list(next), at_hi), Lex.run(String.to_list(low), at_lo), out,
            run_low_u(low, hi, bf), low_run(l1, l2, l3, l4, M2.and_left(q2, M1.surs(hi, lo), hm), hi,
              surs_lo(hi, lo, hs), bf))))

# well spelled pieces, read inside a string
law spell_lex:
  for +ps: List<&2, D2.Piece>
  for +h: {D2.spell_ok(ps) == True{} : Bool}
  for +bf: List<&2, Char>
  {Lex.run(String.to_list(D2.spell(ps)), Lex.Lex{Lex.Str{}, bf, []}) == Lex.Lex{Lex.Str{}, List.reverse.go(&2, Char,
    String.to_list(D2.spelled(ps)), bf), []} : Lex.Lex}

def spell_lex(ps, h, bf):
  match ps:
    case Nil{}:
      {==}
    case +pc <> +tl:
      Equal.trans(Lex.Lex, Lex.run(String.to_list(D2.piece.text(pc) ++ D2.spell(tl)), Lex.Lex{Lex.Str{}, bf, []}),
        Lex.run(String.to_list(D2.spell(tl)), Lex.Lex{Lex.Str{}, D2.piece.char(pc) <> bf, []}), Lex.Lex{Lex.Str{},
        List.reverse.go(&2, Char, String.to_list(D2.spelled(tl)), D2.piece.char(pc) <> bf), []},
        M3.seq(D2.piece.text(pc), D2.spell(tl), Lex.Lex{Lex.Str{}, bf, []}, Lex.Lex{Lex.Str{},
        D2.piece.char(pc) <> bf, []}, piece_lex(pc, M2.and_left(D2.piece.ok(pc), D2.spell_ok(tl), h), bf)),
        spell_lex(tl, M2.and_right(D2.piece.ok(pc), D2.spell_ok(tl), h), D2.piece.char(pc) <> bf))

# a token on top of a reversed prefix
law rev_snoc_t:
  for +pre: List<&2, Lex.Tok>
  for +tt: Lex.Tok
  for +acc: List<&2, Lex.Tok>
  {List.reverse.go(&2, Lex.Tok, List.append(&2, Lex.Tok, pre, [tt]), acc) == tt <> List.reverse.go(&2, Lex.Tok, pre,
    acc) : List<&2, Lex.Tok>}

def rev_snoc_t(pre, tt, acc):
  match pre:
    case Nil{}:
      {==}
    case +hd <> +tl:
      rev_snoc_t(tl, tt, hd <> acc)

# a string read back from its reversed characters
law text_k:
  for +kk: String
  {Lex.text(List.reverse.go(&2, Char, String.to_list(kk), [])) == kk : String}

def text_k(kk):
  Equal.trans(String, Lex.text(List.reverse.go(&2, Char, String.to_list(kk), [])),
    String.from_list(String.to_list(kk)) ++ "", kk, M2.text_revgo(String.to_list(kk), [], ""), Equal.trans(String,
    String.from_list(String.to_list(kk)) ++ "", String.from_list(String.to_list(kk)), kk,
    M2.append_nil(String.from_list(String.to_list(kk))), M2.from_to(kk)))
