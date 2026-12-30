# well spelled string pieces, read by the lexer inside a string
import Base
import ../../src/lex.bend as Lex
import ../../laws/defs/CursorAndNumberRules.bend as D1
import ../../laws/defs/GrammarDerivations.bend as D2
import ./CharacterClasses.bend as M6
import ./CharacterScan.bend as M1
import ./LexemeOrder.bend as M2
import ./LoneSurrogates.bend as M4
import ./OwnedParse.bend as M7
import ./StringTokens.bend as M3
import ./WellFormedCells.bend as M5
import ../../src/facts/words.bend as Words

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

# whether a piece's character is known once the piece is read: after a high
# surrogate's escape alone, only what follows tells it was alone
def settled(pc: D2.Piece) -> Bool:
  match pc:
    case D2.PHigh{_, _, _, _}:
      False{}
    case _:
      True{}

# one well spelled piece, read inside a string
law piece_lex:
  for pc: D2.Piece
  for +h: {D2.piece.ok(pc) == True{} : Bool}
  for h_s: {settled(pc) == True{} : Bool}
  for +bf: List<&2, Char>
  {Lex.run(String.to_list(D2.piece.text(pc)), Lex.Lex{Lex.Str{}, bf, []}) == Lex.Lex{Lex.Str{},
    D2.piece.char(pc) <> bf, []} : Lex.Lex}

def piece_lex(pc, h, h_s, bf):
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

    case D2.PLow{+aa, +bb, +cc, +dd}:
      +cp = {D2.hex4(aa, bb, cc, dd) : U32}
      +q = {M1.quad(aa, bb, cc, dd) : Bool}
      +hp = {M1.pl_ok(aa, bb, cc, dd, h) : {Bool.and(q, D2.lo_sur(cp)) == True{} : Bool}}
      u_piece(D2.PLow{aa, bb, cc, dd}, SCon{aa, SCon{bb, SCon{cc, SCon{dd, ""}}}}, {==}, D2.lone(), {==}, bf,
        uni_run(aa, bb, cc, dd, M2.and_left(q, D2.lo_sur(cp), hp), Lex.SLo{},
          M1.sur_lo(cp, M2.and_right(q, D2.lo_sur(cp), hp)), "", bf))
    case D2.PHigh{_, _, _, _}:
      M2.no({Lex.run(String.to_list(D2.piece.text(pc)), Lex.Lex{Lex.Str{}, bf, []}) == Lex.Lex{Lex.Str{},
        D2.piece.char(pc) <> bf, []} : Lex.Lex}, h_s)

# a high surrogate's escape alone, read inside a string, waits
def high_lex(
  +aa: Char,
  +bb: Char,
  +cc: Char,
  +dd: Char,
  +h: {D2.piece.ok(D2.PHigh{aa, bb, cc, dd}) == True{} : Bool},
  +rest: String,
  +bf: List<&2, Char>
) -> {Lex.run(String.to_list(D2.piece.text(D2.PHigh{aa, bb, cc, dd}) ++ rest), Lex.Lex{Lex.Str{}, bf, []})
  == Lex.run(String.to_list(rest), Lex.Lex{Lex.Hi{D2.hex4(aa, bb, cc, dd)}, bf, []}) : Lex.Lex}:
  +cp = {D2.hex4(aa, bb, cc, dd) : U32}
  +q = {M1.quad(aa, bb, cc, dd) : Bool}
  +hp = {M1.ph_ok(aa, bb, cc, dd, h) : {Bool.and(q, D2.in_hi(cp)) == True{} : Bool}}
  uni_run(aa, bb, cc, dd, M2.and_left(q, D2.in_hi(cp), hp), Lex.SHi{}, M1.sur_hi(cp, M2.and_right(q, D2.in_hi(cp),
    hp)), rest, bf)

# four hex digits of a \u escape that is no low surrogate's, read after a high
# one's, are read as after U+FFFD
def hi_four(
  +aa: Char,
  +bb: Char,
  +cc: Char,
  +dd: Char,
  +h: {M1.quad(aa, bb, cc, dd) == True{} : Bool},
  +key: Lex.Sur,
  +ek: {Lex.unicode.sur(D2.hex4(aa, bb, cc, dd)) == key : Lex.Sur},
  h_k: {M4.is_slo(key) == False{} : Bool},
  +rest: String,
  +hi: U32,
  +bf: List<&2, Char>
) -> {Lex.run(String.to_list(SCon{'\\', SCon{'u', SCon{aa, SCon{bb, SCon{cc, SCon{dd, rest}}}}}}),
  Lex.Lex{Lex.Hi{hi}, bf, []})
  == Lex.run(String.to_list(SCon{'\\', SCon{'u', SCon{aa, SCon{bb, SCon{cc, SCon{dd, rest}}}}}}),
  Lex.Lex{Lex.Str{}, D2.lone() <> bf, []}) : Lex.Lex}:
  Equal.cong(Lex.Lex, Lex.Lex, zz => Lex.run(String.to_list(rest), zz),
    Lex.feed(dd, Lex.feed(cc, Lex.feed(bb, Lex.feed(aa, Lex.Lex{Lex.Lo{3n, 0, hi}, bf, []})))),
    Lex.feed(dd, Lex.feed(cc, Lex.feed(bb, Lex.feed(aa, Lex.Lex{Lex.Uni{3n, 0}, D2.lone() <> bf, []})))),
    M4.hi_digits(aa, bb, cc, dd, h, key, ek, h_k, hi, bf))

# whether the escape `\u` is a two-character one: it is not
law not_u:
  for isu: Bool
  for +uu: U32
  for eu: {U32.is_eq(uu, 117) == isu : Bool}
  for h: {D2.has_char(D2.unesc(Chr{uu})) == True{} : Bool}
  {isu == False{} : Bool}

def not_u(isu, uu, eu, h):
  match isu:
    case True{}:
      M2.no({True{} == False{} : Bool}, Equal.trans(Bool, D2.has_char(D2.unesc(Chr{117})),
        D2.has_char(D2.unesc(Chr{uu})), True{}, Equal.cong(U32, Bool, zz => D2.has_char(D2.unesc(Chr{zz})), 117, uu,
        Equal.sym(U32, uu, 117, Words.ueq(uu, 117, eu))), h))
    case False{}:
      {==}

# a piece after a high surrogate's escape, unless it is a low one's, is read as
# after U+FFFD
law hi_piece:
  for pc: D2.Piece
  for +tl: List<&2, D2.Piece>
  for +h: {D2.piece.ok(pc) == True{} : Bool}
  for h_n: {D2.no_low(pc <> tl) == True{} : Bool}
  for +rest: String
  for +hi: U32
  for +bf: List<&2, Char>
  {Lex.run(String.to_list(D2.piece.text(pc) ++ rest), Lex.Lex{Lex.Hi{hi}, bf, []}) ==
    Lex.run(String.to_list(D2.piece.text(pc) ++ rest), Lex.Lex{Lex.Str{}, D2.lone() <> bf, []}) : Lex.Lex}

def hi_piece(pc, tl, h, h_n, rest, hi, bf):
  match pc:
    case D2.PRaw{ch}:
      match ch:
        case Chr{+uu}:
          +ab = Bool.or(U32.is_eq(uu, 34), Bool.or(U32.is_eq(uu, 92), U32.is_lt(uu, 32)))
          Equal.cong(Lex.Lex, Lex.Lex, zz => Lex.run(String.to_list(rest), zz),
            Lex.feed(Chr{uu}, Lex.Lex{Lex.Hi{hi}, bf, []}),
            Lex.feed(Chr{uu}, Lex.Lex{Lex.Str{}, D2.lone() <> bf, []}),
            M4.hi_char(uu, M3.or_false_l(U32.is_eq(uu, 92), U32.is_lt(uu, 32), M3.or_false_r(U32.is_eq(uu, 34),
              Bool.or(U32.is_eq(uu, 92), U32.is_lt(uu, 32)), M3.not_true(ab, h))), hi, bf, []))
    case D2.PEsc{ch}:
      match ch:
        case Chr{+uu}:
          Equal.cong(Lex.Lex, Lex.Lex, zz => Lex.run(String.to_list(rest), zz),
            Lex.feed(Chr{uu}, Lex.Lex{Lex.HiEsc{hi}, bf, []}),
            Lex.feed(Chr{uu}, Lex.Lex{Lex.Esc{}, D2.lone() <> bf, []}),
            M4.hi_esc(uu, not_u(U32.is_eq(uu, 117), uu, {==}, h), hi, bf, []))
    case D2.PU{+aa, +bb, +cc, +dd}:
      +cp = {D2.hex4(aa, bb, cc, dd) : U32}
      +q = {M1.quad(aa, bb, cc, dd) : Bool}
      +hp = {M1.pu_ok(aa, bb, cc, dd, h) : {Bool.and(q, D2.non_sur(cp)) == True{} : Bool}}
      hi_four(aa, bb, cc, dd, M2.and_left(q, D2.non_sur(cp), hp), Lex.SOk{}, M1.sur_ok(cp, M2.and_right(q,
        D2.non_sur(cp), hp)), {==}, rest, hi, bf)
    case D2.PPair{+h1, +h2, +h3, +h4, +l1, +l2, +l3, +l4}:
      +c1 = {D2.hex4(h1, h2, h3, h4) : U32}
      +c2 = {D2.hex4(l1, l2, l3, l4) : U32}
      +q1 = {M1.quad(h1, h2, h3, h4) : Bool}
      +q2 = {M1.quad(l1, l2, l3, l4) : Bool}
      +more = {Bool.and(q2, M1.surs(c1, c2)) : Bool}
      +hp = {M1.pp_ok(h1, h2, h3, h4, l1, l2, l3, l4, h) : {Bool.and(q1, more) == True{} : Bool}}
      hi_four(h1, h2, h3, h4, M2.and_left(q1, more, hp), Lex.SHi{}, M1.sur_hi(c1, surs_hi(c1, c2, M2.and_right(q2,
        M1.surs(c1, c2), M2.and_right(q1, more, hp)))), {==}, SCon{'\\', SCon{'u', SCon{l1, SCon{l2, SCon{l3,
        SCon{l4, rest}}}}}}, hi, bf)
    case D2.PHigh{+aa, +bb, +cc, +dd}:
      +cp = {D2.hex4(aa, bb, cc, dd) : U32}
      +q = {M1.quad(aa, bb, cc, dd) : Bool}
      +hp = {M1.ph_ok(aa, bb, cc, dd, h) : {Bool.and(q, D2.in_hi(cp)) == True{} : Bool}}
      hi_four(aa, bb, cc, dd, M2.and_left(q, D2.in_hi(cp), hp), Lex.SHi{}, M1.sur_hi(cp, M2.and_right(q, D2.in_hi(cp),
        hp)), {==}, rest, hi, bf)
    case D2.PLow{+aa, +bb, +cc, +dd}:
      M2.no({Lex.run(String.to_list(D2.piece.text(D2.PLow{aa, bb, cc, dd}) ++ rest), Lex.Lex{Lex.Hi{hi}, bf, []}) ==
        Lex.run(String.to_list(D2.piece.text(D2.PLow{aa, bb, cc, dd}) ++ rest), Lex.Lex{Lex.Str{}, D2.lone() <> bf,
        []}) : Lex.Lex}, h_n)

# strings joined from the left or from the right are the same
law app3:
  for aa: String
  for +bb: String
  for +cc: String
  {aa ++ (bb ++ cc) == (aa ++ bb) ++ cc : String}

def app3(aa, bb, cc):
  match aa:
    case SNil{}:
      {==}
    case SCon{+hd, +tl}:
      Equal.cong(String, String, zz => SCon{hd, zz}, tl ++ (bb ++ cc), (tl ++ bb) ++ cc, app3(tl, bb, cc))

# well spelled pieces after a high surrogate's escape, up to the closing
# quotation mark, are read as after U+FFFD
law hi_spell:
  for +ps: List<&2, D2.Piece>
  for +h: {D2.spell_ok(ps) == True{} : Bool}
  for h_n: {D2.no_low(ps) == True{} : Bool}
  for +hi: U32
  for +bf: List<&2, Char>
  {Lex.run(String.to_list(D2.spell(ps) ++ "\""), Lex.Lex{Lex.Hi{hi}, bf, []}) ==
    Lex.run(String.to_list(D2.spell(ps) ++ "\""), Lex.Lex{Lex.Str{}, D2.lone() <> bf, []}) : Lex.Lex}

def hi_spell(ps, h, h_n, hi, bf):
  match ps:
    case Nil{}:
      {==}
    case +pc <> +tl:
      %app3(D2.piece.text(pc), D2.spell(tl), "\"") : {Lex.run(String.to_list(_), Lex.Lex{Lex.Hi{hi}, bf, []}) ==
        Lex.run(String.to_list(_), Lex.Lex{Lex.Str{}, D2.lone() <> bf, []}) : Lex.Lex}
      hi_piece(pc, tl, M1.sp_head(pc, tl, h), h_n, D2.spell(tl) ++ "\"", hi, bf)

# the string token well spelled pieces make, `bf` read before them
def str_end(ps: List<&2, D2.Piece>, bf: List<&2, Char>) -> Lex.Lex:
  Lex.Lex{Lex.Idle{}, [], [Lex.TStr{Lex.text(List.reverse.go(&2, Char, String.to_list(D2.spelled(ps)), bf))}]}

# a piece whose character is known once it is read, with what follows it
law spell_step:
  for +pc: D2.Piece
  for +tl: List<&2, D2.Piece>
  for h: {D2.piece.ok(pc) == True{} : Bool}
  for h_s: {settled(pc) == True{} : Bool}
  for +bf: List<&2, Char>
  for ih: {Lex.run(String.to_list(D2.spell(tl) ++ "\""), Lex.Lex{Lex.Str{}, D2.piece.char(pc) <> bf, []}) == str_end(tl,
      D2.piece.char(pc) <> bf) : Lex.Lex}
  {Lex.run(String.to_list(D2.spell(pc <> tl) ++ "\""), Lex.Lex{Lex.Str{}, bf, []}) == str_end(pc <> tl,
    bf) : Lex.Lex}

def spell_step(pc, tl, h, h_s, bf, ih):
  +text = {D2.piece.text(pc) : String}
  +more = {D2.spell(tl) ++ "\"" : String}
  +at = {Lex.Lex{Lex.Str{}, bf, []} : Lex.Lex}
  +to = {Lex.Lex{Lex.Str{}, D2.piece.char(pc) <> bf, []} : Lex.Lex}
  %app3(text, D2.spell(tl), "\"") : {Lex.run(String.to_list(_), at) == str_end(pc <> tl, bf) : Lex.Lex}
  Equal.trans(Lex.Lex, Lex.run(String.to_list(text ++ more), at), Lex.run(String.to_list(more), to),
    str_end(pc <> tl, bf), M3.seq(text, more, at, to, piece_lex(pc, h, h_s, bf)), ih)

# a high surrogate's escape alone, with what follows it
law spell_high:
  for +aa: Char
  for +bb: Char
  for +cc: Char
  for +dd: Char
  for +tl: List<&2, D2.Piece>
  for +h: {D2.spell_ok(D2.PHigh{aa, bb, cc, dd} <> tl) == True{} : Bool}
  for +bf: List<&2, Char>
  for ih: {Lex.run(String.to_list(D2.spell(tl) ++ "\""), Lex.Lex{Lex.Str{}, D2.lone() <> bf, []}) == str_end(tl,
      D2.lone() <> bf) : Lex.Lex}
  {Lex.run(String.to_list(D2.spell(D2.PHigh{aa, bb, cc, dd} <> tl) ++ "\""), Lex.Lex{Lex.Str{}, bf, []})
    == str_end(D2.PHigh{aa, bb, cc, dd} <> tl, bf) : Lex.Lex}

def spell_high(aa, bb, cc, dd, tl, h, bf, ih):
  +pc = {D2.PHigh{aa, bb, cc, dd} : D2.Piece}
  +text = {D2.piece.text(pc) : String}
  +more = {D2.spell(tl) ++ "\"" : String}
  +at = {Lex.Lex{Lex.Str{}, bf, []} : Lex.Lex}
  +wait = {Lex.run(String.to_list(more), Lex.Lex{Lex.Hi{D2.hex4(aa, bb, cc, dd)}, bf, []}) : Lex.Lex}
  +to = {Lex.run(String.to_list(more), Lex.Lex{Lex.Str{}, D2.lone() <> bf, []}) : Lex.Lex}
  %app3(text, D2.spell(tl), "\"") : {Lex.run(String.to_list(_), at) == str_end(pc <> tl, bf) : Lex.Lex}
  Equal.trans(Lex.Lex, Lex.run(String.to_list(text ++ more), at), wait, str_end(pc <> tl, bf),
    high_lex(aa, bb, cc, dd, M1.sp_head(pc, tl, h), more, bf),
    Equal.trans(Lex.Lex, wait, to, str_end(pc <> tl, bf),
      hi_spell(tl, M1.sp_tail(pc, tl, h), M1.sp_apart(pc, tl, h), D2.hex4(aa, bb, cc, dd), bf), ih))

# well spelled pieces and the closing quotation mark, read inside a string
law spell_lex:
  for +ps: List<&2, D2.Piece>
  for +h: {D2.spell_ok(ps) == True{} : Bool}
  for +bf: List<&2, Char>
  {Lex.run(String.to_list(D2.spell(ps) ++ "\""), Lex.Lex{Lex.Str{}, bf, []}) == str_end(ps, bf) : Lex.Lex}

def spell_lex(ps, h, bf):
  match ps:
    case Nil{}:
      {==}
    case D2.PHigh{+aa, +bb, +cc, +dd} <> +tl:
      spell_high(aa, bb, cc, dd, tl, h, bf, spell_lex(tl, M1.sp_tail(D2.PHigh{aa, bb, cc, dd}, tl, h),
        D2.lone() <> bf))
    case D2.PRaw{+ch} <> +tl:
      spell_step(D2.PRaw{ch}, tl, M1.sp_head(D2.PRaw{ch}, tl, h), {==}, bf, spell_lex(tl, M1.sp_tail(D2.PRaw{ch}, tl,
        h), ch <> bf))
    case D2.PEsc{+ch} <> +tl:
      spell_step(D2.PEsc{ch}, tl, M1.sp_head(D2.PEsc{ch}, tl, h), {==}, bf, spell_lex(tl, M1.sp_tail(D2.PEsc{ch}, tl,
        h), D2.piece.char(D2.PEsc{ch}) <> bf))
    case D2.PU{+aa, +bb, +cc, +dd} <> +tl:
      +pc = {D2.PU{aa, bb, cc, dd} : D2.Piece}
      spell_step(pc, tl, M1.sp_head(pc, tl, h), {==}, bf, spell_lex(tl, M1.sp_tail(pc, tl, h),
        D2.piece.char(pc) <> bf))
    case D2.PPair{+h1, +h2, +h3, +h4, +l1, +l2, +l3, +l4} <> +tl:
      +pc = {D2.PPair{h1, h2, h3, h4, l1, l2, l3, l4} : D2.Piece}
      spell_step(pc, tl, M1.sp_head(pc, tl, h), {==}, bf, spell_lex(tl, M1.sp_tail(pc, tl, h),
        D2.piece.char(pc) <> bf))
    case D2.PLow{+aa, +bb, +cc, +dd} <> +tl:
      +pc = {D2.PLow{aa, bb, cc, dd} : D2.Piece}
      spell_step(pc, tl, M1.sp_head(pc, tl, h), {==}, bf, spell_lex(tl, M1.sp_tail(pc, tl, h),
        D2.lone() <> bf))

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

# a string's pieces, its closing quotation mark and what follows, read inside
# it, whatever tokens came before
law spell_in:
  for +ps: List<&2, D2.Piece>
  for +h: {D2.spell_ok(ps) == True{} : Bool}
  for +rest: String
  for +acc: List<&2, Lex.Tok>
  {Lex.run(String.to_list(D2.spell(ps) ++ "\"" ++ rest), Lex.Lex{Lex.Str{}, [], acc}) ==
    Lex.run(String.to_list(rest), Lex.Lex{Lex.Idle{}, [], Lex.TStr{D2.spelled(ps)} <> acc}) : Lex.Lex}

def spell_in(ps, h, rest, acc):
  +body = {D2.spell(ps) ++ "\"" : String}
  +from = {Lex.Lex{Lex.Str{}, [], acc} : Lex.Lex}
  +to = {Lex.Lex{Lex.Idle{}, [], Lex.TStr{D2.spelled(ps)} <> acc} : Lex.Lex}
  +end = {str_end(ps, []) : Lex.Lex}
  es = Equal.sym(String, D2.spell(ps) ++ "\"" ++ rest, body ++ rest, app3(D2.spell(ps), "\"", rest))
  %es : {Lex.run(String.to_list(_), from) == Lex.run(String.to_list(rest), to) : Lex.Lex}
  M3.seq(body, rest, from, to, Equal.trans(Lex.Lex, Lex.run(String.to_list(body), from),
    M6.lex.app(Lex.run(String.to_list(body), Lex.Lex{Lex.Str{}, [], []}), acc), to,
    M7.run_pass(String.to_list(body), Lex.Lex{Lex.Str{}, [], []}, acc),
    Equal.trans(Lex.Lex, M6.lex.app(Lex.run(String.to_list(body), Lex.Lex{Lex.Str{}, [], []}), acc),
      M6.lex.app(end, acc), to, Equal.cong(Lex.Lex, Lex.Lex, zz => M6.lex.app(zz, acc),
        Lex.run(String.to_list(body), Lex.Lex{Lex.Str{}, [], []}), end, spell_lex(ps, h, [])),
      Equal.cong(String, Lex.Lex, zz => Lex.Lex{Lex.Idle{}, [], Lex.TStr{zz} <> acc},
        Lex.text(List.reverse.go(&2, Char, String.to_list(D2.spelled(ps)), [])), D2.spelled(ps),
        text_k(D2.spelled(ps))))))
