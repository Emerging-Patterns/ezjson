# proofs of laws/EscapesDecode.bend
import Base
import ../src/value.bend as V
import ../main.bend as Ezjson
import ../src/lex.bend as Lex
import ../src/parse.bend as Parse
import ../laws/EscapesDecode.bend as Laws
import ../laws/defs/CursorAndNumberRules.bend as D1
import ../laws/defs/GrammarDerivations.bend as D2
import ./lemmas/ArrayLength.bend as M1
import ./lemmas/CharacterClasses.bend as M2
import ./lemmas/CharacterScan.bend as M3
import ./lemmas/ErrorToken.bend as M4
import ./lemmas/LexemeOrder.bend as M5
import ./lemmas/LexerErrorSticks.bend as M6
import ./lemmas/LoneSurrogates.bend as M10
import ./lemmas/OwnedParse.bend as M7
import ./lemmas/StringPieceLexing.bend as M9
import ./lemmas/StringTokens.bend as M8
import ./lemmas/WellFormedCells.bend as M11
import ./lemmas/ReaderFeed.bend as Rd
import ../src/facts/words.bend as Words

# the character after a backslash, when it is no escape at all
law esc_to_bad:
  for +uu: U32
  for +bf: List<&2, Char>
  for h_u: {U32.is_eq(uu, 117) == False{} : Bool}
  for h_e: {D2.unesc(Chr{uu}) == None{} : Maybe<&2, Char>}
  {Lex.feed(Chr{uu}, Lex.Lex{Lex.Esc{}, bf, []}) == Lex.Lex{Lex.Bad{}, [], []} : Lex.Lex}

def esc_to_bad(uu, bf, h_u, h_e):
  hu = Equal.sym(Bool, U32.is_eq(uu, 117), False{}, h_u)
  %hu : {Lex.escape.go(Chr{uu}, bf, [], _) == Lex.Lex{Lex.Bad{}, [], []} : Lex.Lex}
  es = Equal.sym(Maybe<&2, Char>, D2.unesc(Chr{uu}), None{}, h_e)
  %es : {Lex.escape.put(_, bf, []) == Lex.Lex{Lex.Bad{}, [], []} : Lex.Lex}
  {==}

# the decoded string, read back from the buffer
law esc_text:
  for +pre: String
  for +cc: Char
  for +post: String
  {Lex.text(List.reverse.go(&2, Char, String.to_list(post), cc <> List.reverse.go(&2, Char, String.to_list(pre),
    []))) == pre ++ SCon{cc, post} : String}

def esc_text(pre, cc, post):
  Equal.trans(String, Lex.text(List.reverse.go(&2, Char, String.to_list(post), cc <> List.reverse.go(&2, Char,
    String.to_list(pre), []))), Lex.text.go(List.reverse.go(&2, Char, String.to_list(pre), []), SCon{cc,
    String.from_list(String.to_list(post)) ++ ""}), pre ++ SCon{cc, post}, M5.text_revgo(String.to_list(post),
    cc <> List.reverse.go(&2, Char, String.to_list(pre), []), ""),
    Equal.trans(String, Lex.text.go(List.reverse.go(&2, Char, String.to_list(pre), []), SCon{cc,
      String.from_list(String.to_list(post)) ++ ""}), String.from_list(String.to_list(pre)) ++ SCon{cc,
      String.from_list(String.to_list(post)) ++ ""}, pre ++ SCon{cc, post}, M5.text_revgo(String.to_list(pre), [],
      SCon{cc, String.from_list(String.to_list(post)) ++ ""}),
    Equal.trans(String, String.from_list(String.to_list(pre)) ++ SCon{cc,
      String.from_list(String.to_list(post)) ++ ""}, pre ++ SCon{cc, String.from_list(String.to_list(post)) ++ ""},
      pre ++ SCon{cc, post},
    Equal.cong(String, String, zz => zz ++ SCon{cc, String.from_list(String.to_list(post)) ++ ""},
      String.from_list(String.to_list(pre)), pre, M5.from_to(pre)),
    Equal.cong(String, String, zz => pre ++ SCon{cc, zz}, String.from_list(String.to_list(post)) ++ "", post,
      Equal.trans(String, String.from_list(String.to_list(post)) ++ "", String.from_list(String.to_list(post)), post,
        M5.append_nil(String.from_list(String.to_list(post))),
        M5.from_to(post))))))

# a text the lexer reads as one character in a string
def Reads(mid: String, +cc: Char) -> Type:
  @bf: List<&2, Char> -> {Lex.run(String.to_list(mid), Lex.Lex{Lex.Str{}, bf, []})
    == Lex.Lex{Lex.Str{}, cc <> bf, []} : Lex.Lex}

# a string with raw characters, an escape and raw characters, read by the
# character lexer
def in_str(
  +pre: String,
  +mid: String,
  +cc: Char,
  +post: String,
  +tail: String,
  et: {mid ++ (post ++ "\"") == tail : String},
  +h_p: {D1.raw_ok(String.to_list(pre)) == True{} : Bool},
  em: Reads(mid, cc),
  +h_q: {D1.raw_ok(String.to_list(post)) == True{} : Bool}
) -> {Lex.finish(Lex.run(String.to_list("\"" ++ (pre ++ tail)), Lex.Lex{Lex.Idle{}, [],
  []})) == [Lex.TStr{pre ++ SCon{cc, post}}]
  : List<&2, Lex.Tok>}:
  %et : {Lex.finish(Lex.run(String.to_list("\"" ++ (pre ++ _)), Lex.Lex{Lex.Idle{}, [],
    []})) == [Lex.TStr{pre ++ SCon{cc, post}}]
    : List<&2, Lex.Tok>}
  +from = {Lex.Lex{Lex.Idle{}, [], []} : Lex.Lex}
  +more = {post ++ "\"" : String}
  +body = {pre ++ (mid ++ more) : String}
  +b1 = {List.reverse.go(&2, Char, String.to_list(pre), []) : List<&2, Char>}
  +b2 = {List.reverse.go(&2, Char, String.to_list(post), cc <> b1) : List<&2, Char>}
  +s0 = {Lex.Lex{Lex.Str{}, [], []} : Lex.Lex}
  +s1 = {Lex.Lex{Lex.Str{}, b1, []} : Lex.Lex}
  +s2 = {Lex.Lex{Lex.Str{}, cc <> b1, []} : Lex.Lex}
  +s3 = {Lex.Lex{Lex.Str{}, b2, []} : Lex.Lex}
  +last = {Lex.run(String.to_list("\""), s3) : Lex.Lex}
  +r1 = {Lex.run(String.to_list(body), s0) : Lex.Lex}
  +r2 = {Lex.run(String.to_list(mid ++ more), s1) : Lex.Lex}
  +r3 = {Lex.run(String.to_list(more), s2) : Lex.Lex}
  Equal.trans(List<&2, Lex.Tok>, Lex.finish(Lex.run(String.to_list("\"" ++ body), from)), Lex.finish(last),
    [Lex.TStr{pre ++ SCon{cc, post}}],
    Equal.cong(Lex.Lex, List<&2, Lex.Tok>, zz => Lex.finish(zz), Lex.run(String.to_list("\"" ++ body), from), last,
      Equal.trans(Lex.Lex, Lex.run(String.to_list("\"" ++ body), from), r1, last,
        M8.seq("\"", body, from, s0, {==}),
        Equal.trans(Lex.Lex, r1, r2, last,
          M8.seq(pre, mid ++ more, s0, s1, M8.lex_raw(String.to_list(pre), h_p, [], [])),
          Equal.trans(Lex.Lex, r2, r3, last, M8.seq(mid, more, s1, s2, em(b1)),
            M8.seq(post, "\"", s2, s3, M8.lex_raw(String.to_list(post), h_q, cc <> b1, [])))))),
    Equal.cong(String, List<&2, Lex.Tok>, zz => [Lex.TStr{zz}], Lex.text(b2), pre ++ SCon{cc, post},
      esc_text(pre, cc, post)))

# the same for any well spelled piece
def piece_str(
  +pre: String,
  +pc: D2.Piece,
  +cc: Char,
  ec: {D2.piece.char(pc) == cc : Char},
  +post: String,
  +tail: String,
  et: {D2.piece.text(pc) ++ (post ++ "\"") == tail : String},
  +h_p: {D1.raw_ok(String.to_list(pre)) == True{} : Bool},
  +h_c: {D2.piece.ok(pc) == True{} : Bool},
  +h_k: {M9.settled(pc) == True{} : Bool},
  +h_q: {D1.raw_ok(String.to_list(post)) == True{} : Bool}
) -> {Lex.finish(Lex.run(String.to_list("\"" ++ (pre ++ tail)), Lex.Lex{Lex.Idle{}, [],
  []})) == [Lex.TStr{pre ++ SCon{cc, post}}]
  : List<&2, Lex.Tok>}:
  %ec : {Lex.finish(Lex.run(String.to_list("\"" ++ (pre ++ tail)), Lex.Lex{Lex.Idle{}, [],
    []})) == [Lex.TStr{pre ++ SCon{_, post}}]
    : List<&2, Lex.Tok>}
  in_str(pre, D2.piece.text(pc), D2.piece.char(pc), post, tail, et, h_p, +bf => M9.piece_lex(pc, h_c, h_k, bf), h_q)

# a text the character lexer reads as one string token parses as its string
def str_parse(
  +txt: String,
  +body: String,
  h: {Lex.finish(Lex.run(String.to_list(txt), Lex.Lex{Lex.Idle{}, [], []})) == [Lex.TStr{body}] : List<&2, Lex.Tok>}
) -> {D1.str_of(Ezjson.parse(txt)) == Some{body} : Maybe<&2, String>}:
  %Rd.told(txt) : {D1.str_of(_) == Some{body} : Maybe<&2, String>}
  +toks = {Lex.finish(Lex.run(String.to_list(txt), Lex.Lex{Lex.Idle{}, [], []})) : List<&2, Lex.Tok>}
  M8.one_str(Lex.tokens(txt), body, Equal.trans(List<&2, Lex.Tok>, M5.dens(Lex.tokens(txt)), M5.dens(toks),
    [Lex.TStr{body}], {==},
    Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, zz => M5.dens(zz), toks, [Lex.TStr{body}], h)))

# the character lexer on a string with a two-character escape
law esc_lex:
  for +pre: String
  for +uu: U32
  for +cc: Char
  for +post: String
  for +h_p: {D1.raw_ok(String.to_list(pre)) == True{} : Bool}
  for +h_e: {D2.unesc(Chr{uu}) == Some{cc} : Maybe<&2, Char>}
  for +h_q: {D1.raw_ok(String.to_list(post)) == True{} : Bool}
  {Lex.finish(Lex.run(String.to_list("\"" ++ pre ++ SCon{'\\', SCon{Chr{uu}, post}} ++ "\""), Lex.Lex{Lex.Idle{}, [],
    []})) == [Lex.TStr{pre ++ SCon{cc, post}}] : List<&2, Lex.Tok>}

def esc_lex(pre, uu, cc, post, h_p, h_e, h_q):
  in_str(pre, SCon{'\\', SCon{Chr{uu}, ""}}, cc, post, SCon{'\\', SCon{Chr{uu}, post}} ++ "\"", {==}, h_p,
    +bf => M3.esc_to(U32.is_eq(uu, 117), uu, cc, bf, {==}, h_e), h_q)

def Laws.esc_decodes(pre, ch, cc, post, h_p, h_e, h_q, h_s):
  match ch:
    case Chr{+uu}:
      str_parse("\"" ++ pre ++ SCon{'\\', SCon{Chr{uu}, post}} ++ "\"", pre ++ SCon{cc, post},
        esc_lex(pre, uu, cc, post, h_p, h_e, h_q))

# the character lexer on a string with a bad escape
law esc_bad_lex:
  for +pre: String
  for +uu: U32
  for +rest: String
  for +h_p: {D1.raw_ok(String.to_list(pre)) == True{} : Bool}
  for +h_u: {U32.is_eq(uu, 117) == False{} : Bool}
  for +h_e: {D2.unesc(Chr{uu}) == None{} : Maybe<&2, Char>}
  {Lex.finish(Lex.run(String.to_list("\"" ++ pre ++ SCon{'\\', SCon{Chr{uu}, rest}}), Lex.Lex{Lex.Idle{}, [],
    []})) == [Lex.TBad{}] : List<&2, Lex.Tok>}

def esc_bad_lex(pre, uu, rest, h_p, h_u, h_e):
  Equal.trans(List<&2, Lex.Tok>, Lex.finish(Lex.run(String.to_list("\"" ++ pre ++ SCon{'\\', SCon{Chr{uu}, rest}}),
    Lex.Lex{Lex.Idle{}, [], []})), Lex.finish(Lex.run(String.to_list(pre ++ SCon{'\\', SCon{Chr{uu}, rest}}),
    Lex.Lex{Lex.Str{}, [], []})), [Lex.TBad{}], Equal.cong(Lex.Lex, List<&2, Lex.Tok>, zz => Lex.finish(zz),
    Lex.run(String.to_list("\"" ++ pre ++ SCon{'\\', SCon{Chr{uu}, rest}}), Lex.Lex{Lex.Idle{}, [], []}),
    Lex.run(String.to_list(pre ++ SCon{'\\', SCon{Chr{uu}, rest}}), Lex.Lex{Lex.Str{}, [], []}),
    M8.seq("\"", pre ++ SCon{'\\', SCon{Chr{uu}, rest}}, Lex.Lex{Lex.Idle{}, [], []}, Lex.Lex{Lex.Str{}, [], []},
        {==})),
    Equal.trans(List<&2, Lex.Tok>, Lex.finish(Lex.run(String.to_list(pre ++ SCon{'\\', SCon{Chr{uu}, rest}}),
      Lex.Lex{Lex.Str{}, [], []})), Lex.finish(Lex.run(String.to_list(SCon{'\\', SCon{Chr{uu}, rest}}),
      Lex.Lex{Lex.Str{}, List.reverse.go(&2, Char, String.to_list(pre), []), []})), [Lex.TBad{}], Equal.cong(Lex.Lex,
      List<&2, Lex.Tok>, zz => Lex.finish(zz), Lex.run(String.to_list(pre ++ SCon{'\\', SCon{Chr{uu}, rest}}),
      Lex.Lex{Lex.Str{}, [], []}), Lex.run(String.to_list(SCon{'\\', SCon{Chr{uu}, rest}}), Lex.Lex{Lex.Str{},
      List.reverse.go(&2, Char, String.to_list(pre), []), []}),
    M8.seq(pre, SCon{'\\', SCon{Chr{uu}, rest}}, Lex.Lex{Lex.Str{}, [], []}, Lex.Lex{Lex.Str{}, List.reverse.go(&2,
        Char,
      String.to_list(pre), []), []}, M8.lex_raw(String.to_list(pre), h_p, [], []))),
    Equal.trans(List<&2, Lex.Tok>, Lex.finish(Lex.run(String.to_list(SCon{'\\', SCon{Chr{uu}, rest}}),
      Lex.Lex{Lex.Str{}, List.reverse.go(&2, Char, String.to_list(pre), []), []})),
      Lex.finish(Lex.run(String.to_list(rest), Lex.Lex{Lex.Bad{}, [], []})), [Lex.TBad{}], Equal.cong(Lex.Lex, List<&2,
      Lex.Tok>, zz => Lex.finish(Lex.run(String.to_list(rest), zz)), Lex.feed(Chr{uu}, Lex.Lex{Lex.Esc{},
      List.reverse.go(&2, Char, String.to_list(pre), []), []}),
    Lex.Lex{Lex.Bad{}, [], []}, esc_to_bad(uu, List.reverse.go(&2, Char, String.to_list(pre), []), h_u, h_e)),
    Equal.cong(Lex.Lex, List<&2, Lex.Tok>, zz => Lex.finish(zz), Lex.run(String.to_list(rest), Lex.Lex{Lex.Bad{}, [],
      []}), Lex.Lex{Lex.Bad{}, [], []}, M6.bad_run(String.to_list(rest))))))

def Laws.esc_bad(pre, ch, rest, h_p, h_e, h_u, h_s):
  match ch:
    case Chr{+uu}:
      +txt = {"\"" ++ pre ++ SCon{'\\', SCon{Chr{uu}, rest}} : String}
      %Rd.told(txt) : {_ == None{} : Maybe<&2, V.Json>}
      M4.lex_none(txt, h_s, Equal.cong(List<&2, Lex.Tok>, Bool, zz => M4.has_bad(zz),
        Lex.finish(Lex.run(String.to_list(txt), Lex.Lex{Lex.Idle{}, [], []})), [Lex.TBad{}], esc_bad_lex(pre, uu, rest,
          h_p, h_u, h_e)))

# the character lexer on a string with a \u escape
law esc_u_lex:
  for +pre: String
  for +aa: Char
  for +bb: Char
  for +cc: Char
  for +dd: Char
  for +post: String
  for +h_p: {D1.raw_ok(String.to_list(pre)) == True{} : Bool}
  for +h_h: {Bool.and(D2.hexd(aa), Bool.and(D2.hexd(bb), Bool.and(D2.hexd(cc), D2.hexd(dd)))) == True{} : Bool}
  for +h_n: {D2.non_sur(D2.hex4(aa, bb, cc, dd)) == True{} : Bool}
  for +h_q: {D1.raw_ok(String.to_list(post)) == True{} : Bool}
  {Lex.finish(Lex.run(String.to_list("\"" ++ pre ++ SCon{'\\', SCon{'u', SCon{aa, SCon{bb, SCon{cc, SCon{dd,
    post}}}}}} ++ "\""), Lex.Lex{Lex.Idle{}, [], []})) == [Lex.TStr{pre ++ SCon{Chr{D2.hex4(aa, bb, cc, dd)},
    post}}] : List<&2, Lex.Tok>}

def esc_u_lex(pre, aa, bb, cc, dd, post, h_p, h_h, h_n, h_q):
  piece_str(pre, D2.PU{aa, bb, cc, dd}, Chr{D2.hex4(aa, bb, cc, dd)}, {==}, post, SCon{'\\', SCon{'u', SCon{aa,
    SCon{bb, SCon{cc, SCon{dd, post}}}}}} ++ "\"", {==}, h_p,
    M3.pu_is(aa, bb, cc, dd, h_h, h_n), {==}, h_q)

def Laws.esc_u(pre, aa, bb, cc, dd, post, h_p, h_h, h_n, h_q, h_s):
  str_parse("\"" ++ pre ++ SCon{'\\', SCon{'u', SCon{aa, SCon{bb, SCon{cc, SCon{dd, post}}}}}} ++ "\"",
    pre ++ SCon{Chr{D2.hex4(aa, bb, cc, dd)}, post},
    esc_u_lex(pre, aa, bb, cc, dd, post, h_p, h_h, h_n, h_q))

# the character lexer on a string with a surrogate pair
law esc_pair_lex:
  for +pre: String
  for +h1: Char
  for +h2: Char
  for +h3: Char
  for +h4: Char
  for +l1: Char
  for +l2: Char
  for +l3: Char
  for +l4: Char
  for +post: String
  for +h_p: {D1.raw_ok(String.to_list(pre)) == True{} : Bool}
  for +h_h: {Bool.and(D2.hexd(h1), Bool.and(D2.hexd(h2), Bool.and(D2.hexd(h3), D2.hexd(h4)))) == True{} : Bool}
  for +h_l: {Bool.and(D2.hexd(l1), Bool.and(D2.hexd(l2), Bool.and(D2.hexd(l3), D2.hexd(l4)))) == True{} : Bool}
  for +h_hi: {D2.in_hi(D2.hex4(h1, h2, h3, h4)) == True{} : Bool}
  for +h_lo: {D2.lo_sur(D2.hex4(l1, l2, l3, l4)) == True{} : Bool}
  for +h_q: {D1.raw_ok(String.to_list(post)) == True{} : Bool}
  {Lex.finish(Lex.run(String.to_list("\"" ++ pre ++ SCon{'\\', SCon{'u', SCon{h1, SCon{h2, SCon{h3, SCon{h4, SCon{'\\',
    SCon{'u', SCon{l1, SCon{l2, SCon{l3, SCon{l4, post}}}}}}}}}}}} ++ "\""), Lex.Lex{Lex.Idle{}, [],
    []})) == [Lex.TStr{pre ++ SCon{Chr{D1.pair(D2.hex4(h1, h2, h3, h4), D2.hex4(l1, l2, l3, l4))},
    post}}] : List<&2, Lex.Tok>}

def esc_pair_lex(pre, h1, h2, h3, h4, l1, l2, l3, l4, post, h_p, h_h, h_l, h_hi, h_lo, h_q):
  piece_str(pre, D2.PPair{h1, h2, h3, h4, l1, l2, l3, l4}, Chr{D1.pair(D2.hex4(h1, h2, h3, h4), D2.hex4(l1, l2, l3,
    l4))}, {==}, post, SCon{'\\', SCon{'u', SCon{h1, SCon{h2, SCon{h3, SCon{h4, SCon{'\\', SCon{'u', SCon{l1, SCon{l2,
    SCon{l3, SCon{l4, post}}}}}}}}}}}} ++ "\"", {==}, h_p,
    M3.pp_is(h1, h2, h3, h4, l1, l2, l3, l4, h_h, h_l, h_hi, h_lo), {==}, h_q)

def Laws.esc_pair(pre, h1, h2, h3, h4, l1, l2, l3, l4, post, h_p, h_h, h_l, h_hi, h_lo, h_q, h_s):
  str_parse("\"" ++ pre ++ SCon{'\\', SCon{'u', SCon{h1, SCon{h2, SCon{h3, SCon{h4, SCon{'\\', SCon{'u', SCon{l1,
    SCon{l2, SCon{l3, SCon{l4, post}}}}}}}}}}}} ++ "\"", pre ++ SCon{Chr{D1.pair(D2.hex4(h1, h2, h3, h4), D2.hex4(l1,
    l2, l3, l4))}, post},
    esc_pair_lex(pre, h1, h2, h3, h4, l1, l2, l3, l4, post, h_p, h_h, h_l, h_hi, h_lo, h_q))

# the rejecting lexer rejects whatever follows
law rej_bad:
  for +cs: List<&2, Char>
  M4.rj(Lex.run(cs, Lex.Lex{Lex.Bad{}, [], []}))

def rej_bad(cs):
  Equal.cong(Lex.Lex, Bool, zz => M4.has_bad(Lex.finish(zz)), Lex.run(cs, Lex.Lex{Lex.Bad{}, [], []}),
      Lex.Lex{Lex.Bad{},
    [], []}, M6.bad_run(cs))

# the low half of lo_key
law lo_key.lo:
  for g2: Bool
  for l2: Bool
  for h: {Bool.and(g2, l2) == False{} : Bool}
  {M10.is_slo(Lex.unicode.sur.lo(g2, l2)) == False{} : Bool}

def lo_key.lo(g2, l2, h):
  match g2 l2:
    case True{} True{}:
      Empty.absurd({M10.is_slo(Lex.unicode.sur.lo(True{}, True{})) == False{} : Bool}, M1.true_false(h))
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

# lo_key, with the high range tests named
law lo_key.go:
  for g1: Bool
  for l1: Bool
  for +cp: U32
  for h: {Bool.and(Bool.not(Bool.and(g1, l1)), D2.in_lo(cp)) == False{} : Bool}
  {M10.is_slo(Lex.unicode.sur.hi(cp, g1, l1)) == False{} : Bool}

def lo_key.go(g1, l1, cp, h):
  match g1 l1:
    case True{} True{}:
      {==}
    case True{} False{}:
      lo_key.lo(U32.is_ge(cp, 56320), U32.is_le(cp, 57343), h)
    case False{} True{}:
      lo_key.lo(U32.is_ge(cp, 56320), U32.is_le(cp, 57343), h)
    case False{} False{}:
      lo_key.lo(U32.is_ge(cp, 56320), U32.is_le(cp, 57343), h)

# a code point that is no low surrogate is not read as one
law lo_key:
  for +cp: U32
  for h: {D2.lo_sur(cp) == False{} : Bool}
  {M10.is_slo(Lex.unicode.sur(cp)) == False{} : Bool}

def lo_key(cp, h):
  lo_key.go(U32.is_ge(cp, 55296), U32.is_le(cp, 56319), cp, h)

# a \u escape's last digit, when there is a character for it
law uni_rej.z:
  for ok: Bool
  for +acc: U32
  for +hd: Char
  for +tl: List<&2, Char>
  for +bf: List<&2, Char>
  for e: {D2.hexd(hd) == ok : Bool}
  for h: {Bool.and(ok, True{}) == False{} : Bool}
  M4.rj(Lex.run(hd <> tl, Lex.Lex{Lex.Uni{0n, acc}, bf, []}))

def uni_rej.z(ok, acc, hd, tl, bf, e, h):
  match ok:
    case True{}:
      Empty.absurd(M4.rj(Lex.run(hd <> tl, Lex.Lex{Lex.Uni{0n, acc}, bf, []})), M1.true_false(h))
    case False{}:
      es = Equal.sym(Bool, D2.hexd(hd), False{}, e)
      %es : M4.rj(Lex.run(tl, Lex.unicode.go(0n, acc, hd, bf, [], _)))
      rej_bad(tl)

# a \u escape's digit before its last, when there is a character for it
law uni_rej.s:
  for ok: Bool
  for +p: Nat
  for +acc: U32
  for +hd: Char
  for +tl: List<&2, Char>
  for +bf: List<&2, Char>
  for e: {D2.hexd(hd) == ok : Bool}
  for h: {Bool.and(ok, Laws.hexn(1n+p, tl)) == False{} : Bool}
  for ih: {Laws.hexn(1n+p, tl) == False{} : Bool} -> M4.rj(Lex.run(tl, Lex.Lex{Lex.Uni{p, D2.hex.acc(acc, hd)}, bf,
      []}))
  M4.rj(Lex.run(hd <> tl, Lex.Lex{Lex.Uni{1n+p, acc}, bf, []}))

def uni_rej.s(ok, p, acc, hd, tl, bf, e, h, ih):
  match ok:
    case True{}:
      es = Equal.sym(Bool, D2.hexd(hd), True{}, e)
      %es : M4.rj(Lex.run(tl, Lex.unicode.go(1n+p, acc, hd, bf, [], _)))
      ih(h)
    case False{}:
      es = Equal.sym(Bool, D2.hexd(hd), False{}, e)
      %es : M4.rj(Lex.run(tl, Lex.unicode.go(1n+p, acc, hd, bf, [], _)))
      rej_bad(tl)

# a \u escape whose digits run short is rejected
law uni_rej:
  for cs: List<&2, Char>
  for left: Nat
  for +acc: U32
  for +bf: List<&2, Char>
  for h: {Laws.hexn(1n+left, cs) == False{} : Bool}
  M4.rj(Lex.run(cs, Lex.Lex{Lex.Uni{left, acc}, bf, []}))

def uni_rej(cs, left, acc, bf, h):
  match cs:
    case Nil{}:
      {==}
    case +hd <> +tl:
      match left:
        case 0n:
          uni_rej.z(D2.hexd(hd), acc, hd, tl, bf, {==}, h)
        case 1n+(+p):
          uni_rej.s(D2.hexd(hd), p, acc, hd, tl, bf, {==}, h, xx => uni_rej(tl, p, D2.hex.acc(acc, hd), bf, xx))

# two lexer states that end with the same tokens
def ends(xx: Lex.Lex, yy: Lex.Lex) -> Type:
  {Lex.finish(xx) == Lex.finish(yy) : List<&2, Lex.Tok>}

# two equal states do
def ends_same(
  +xx: Lex.Lex,
  +yy: Lex.Lex,
  +cs: List<&2, Char>,
  h: {xx == yy : Lex.Lex}
) -> ends(Lex.run(cs, xx), Lex.run(cs, yy)):
  Equal.cong(Lex.Lex, List<&2, Lex.Tok>, zz => Lex.finish(Lex.run(cs, zz)), xx, yy, h)

# after a high surrogate's escape and \u, the last digit of a code point that
# is no low surrogate, or a character that is no digit
law lo_lone.z:
  for ok: Bool
  for +acc: U32
  for +hi: U32
  for +hd: Char
  for +tl: List<&2, Char>
  for +bf: List<&2, Char>
  for e: {D2.hexd(hd) == ok : Bool}
  for h: {Bool.and(ok, D2.lo_sur(D2.hex.acc(acc, hd))) == False{} : Bool}
  ends(Lex.run(hd <> tl, Lex.Lex{Lex.Lo{0n, acc, hi}, bf, []}), Lex.run(hd <> tl, Lex.Lex{Lex.Uni{0n, acc},
    D2.lone() <> bf, []}))

def lo_lone.z(ok, acc, hi, hd, tl, bf, e, h):
  match ok:
    case True{}:
      es = Equal.sym(Bool, D2.hexd(hd), True{}, e)
      %es : ends(Lex.run(tl, Lex.unicode.low.go(0n, acc, hi, hd, bf, [], _)), Lex.run(tl, Lex.unicode.go(0n, acc, hd,
        D2.lone() <> bf, [], _)))
      +cp = {D2.hex.acc(acc, hd) : U32}
      ends_same(Lex.unicode.low.end(cp, hi, bf, []), Lex.unicode.end(cp, D2.lone() <> bf, []), tl,
        M10.low_other(Lex.unicode.sur(cp), cp, hi, bf, [], lo_key(cp, h)))
    case False{}:
      es = Equal.sym(Bool, D2.hexd(hd), False{}, e)
      %es : ends(Lex.run(tl, Lex.unicode.low.go(0n, acc, hi, hd, bf, [], _)), Lex.run(tl, Lex.unicode.go(0n, acc, hd,
        D2.lone() <> bf, [], _)))
      {==}

# a digit before the last, or a character that is no digit
law lo_lone.s:
  for ok: Bool
  for +p: Nat
  for +acc: U32
  for +hi: U32
  for +hd: Char
  for +tl: List<&2, Char>
  for +bf: List<&2, Char>
  for e: {D2.hexd(hd) == ok : Bool}
  for h: {Bool.and(ok, Laws.lo_tail(tl, p, D2.hex.acc(acc, hd))) == False{} : Bool}
  for ih: {Laws.lo_tail(tl, p, D2.hex.acc(acc, hd)) == False{} : Bool} -> ends(Lex.run(tl, Lex.Lex{Lex.Lo{p,
    D2.hex.acc(acc, hd), hi}, bf, []}), Lex.run(tl, Lex.Lex{Lex.Uni{p, D2.hex.acc(acc, hd)}, D2.lone() <> bf, []}))
  ends(Lex.run(hd <> tl, Lex.Lex{Lex.Lo{1n+p, acc, hi}, bf, []}), Lex.run(hd <> tl, Lex.Lex{Lex.Uni{1n+p, acc},
    D2.lone() <> bf, []}))

def lo_lone.s(ok, p, acc, hi, hd, tl, bf, e, h, ih):
  match ok:
    case True{}:
      es = Equal.sym(Bool, D2.hexd(hd), True{}, e)
      %es : ends(Lex.run(tl, Lex.unicode.low.go(1n+p, acc, hi, hd, bf, [], _)), Lex.run(tl, Lex.unicode.go(1n+p, acc,
        hd, D2.lone() <> bf, [], _)))
      ih(h)
    case False{}:
      es = Equal.sym(Bool, D2.hexd(hd), False{}, e)
      %es : ends(Lex.run(tl, Lex.unicode.low.go(1n+p, acc, hi, hd, bf, [], _)), Lex.run(tl, Lex.unicode.go(1n+p, acc,
        hd, D2.lone() <> bf, [], _)))
      {==}

# what follows a high surrogate's escape and \u, when it does not spell a low
# surrogate, ends as after U+FFFD and \u
law lo_lone:
  for cs: List<&2, Char>
  for left: Nat
  for +acc: U32
  for +hi: U32
  for +bf: List<&2, Char>
  for h: {Laws.lo_tail(cs, left, acc) == False{} : Bool}
  ends(Lex.run(cs, Lex.Lex{Lex.Lo{left, acc, hi}, bf, []}), Lex.run(cs, Lex.Lex{Lex.Uni{left, acc}, D2.lone() <> bf,
    []}))

def lo_lone(cs, left, acc, hi, bf, h):
  match cs:
    case Nil{}:
      {==}
    case +hd <> +tl:
      match left:
        case 0n:
          lo_lone.z(D2.hexd(hd), acc, hi, hd, tl, bf, {==}, h)
        case 1n+(+p):
          lo_lone.s(D2.hexd(hd), p, acc, hi, hd, tl, bf, {==}, h, xx => lo_lone(tl, p, D2.hex.acc(acc, hd), hi, bf,
            xx))

# the character after a high surrogate's escape and a backslash
law hiesc_lone.at:
  for ok: Bool
  for +uu: U32
  for +tl: List<&2, Char>
  for +hi: U32
  for +bf: List<&2, Char>
  for +e: {U32.is_eq(uu, 117) == ok : Bool}
  for h: {Bool.and(ok, Laws.lo_tail(tl, 3n, 0)) == False{} : Bool}
  ends(Lex.run(Chr{uu} <> tl, Lex.Lex{Lex.HiEsc{hi}, bf, []}), Lex.run(Chr{uu} <> tl, Lex.Lex{Lex.Esc{},
    D2.lone() <> bf, []}))

def hiesc_lone.at(ok, uu, tl, hi, bf, e, h):
  match ok:
    case True{}:
      es = Equal.sym(Bool, U32.is_eq(uu, 117), True{}, e)
      %es : ends(Lex.run(tl, Lex.step.hiesc.go(Chr{uu}, hi, bf, [], _)), Lex.run(tl, Lex.escape.go(Chr{uu},
        D2.lone() <> bf, [], _)))
      lo_lone(tl, 3n, 0, hi, bf, h)
    case False{}:
      ends_same(Lex.feed(Chr{uu}, Lex.Lex{Lex.HiEsc{hi}, bf, []}), Lex.feed(Chr{uu}, Lex.Lex{Lex.Esc{},
        D2.lone() <> bf, []}), tl, M10.hi_esc(uu, e, hi, bf, []))

# what follows a high surrogate's escape and a backslash
law hiesc_lone:
  for cs: List<&2, Char>
  for +hi: U32
  for +bf: List<&2, Char>
  for h: {Laws.lo_next.u(cs) == False{} : Bool}
  ends(Lex.run(cs, Lex.Lex{Lex.HiEsc{hi}, bf, []}), Lex.run(cs, Lex.Lex{Lex.Esc{}, D2.lone() <> bf, []}))

def hiesc_lone(cs, hi, bf, h):
  match cs:
    case Nil{}:
      {==}
    case Chr{+uu} <> +tl:
      hiesc_lone.at(U32.is_eq(uu, 117), uu, tl, hi, bf, {==}, h)

# the character after a high surrogate's escape
law hi_lone.at:
  for ok: Bool
  for +uu: U32
  for +tl: List<&2, Char>
  for +hi: U32
  for +bf: List<&2, Char>
  for +e: {U32.is_eq(uu, 92) == ok : Bool}
  for h: {Bool.and(ok, Laws.lo_next.u(tl)) == False{} : Bool}
  ends(Lex.run(Chr{uu} <> tl, Lex.Lex{Lex.Hi{hi}, bf, []}), Lex.run(Chr{uu} <> tl, Lex.Lex{Lex.Str{},
    D2.lone() <> bf, []}))

def hi_lone.at(ok, uu, tl, hi, bf, e, h):
  match ok:
    case True{}:
      es = Equal.sym(U32, uu, 92, Words.ueq(uu, 92, e))
      %es : ends(Lex.run(Chr{_} <> tl, Lex.Lex{Lex.Hi{hi}, bf, []}), Lex.run(Chr{_} <> tl, Lex.Lex{Lex.Str{},
        D2.lone() <> bf, []}))
      hiesc_lone(tl, hi, bf, h)
    case False{}:
      ends_same(Lex.feed(Chr{uu}, Lex.Lex{Lex.Hi{hi}, bf, []}), Lex.feed(Chr{uu}, Lex.Lex{Lex.Str{},
        D2.lone() <> bf, []}), tl, M10.hi_char(uu, e, hi, bf, []))

# what follows a high surrogate's escape, when it is no low one's, ends as
# after U+FFFD
law hi_lone:
  for cs: List<&2, Char>
  for +hi: U32
  for +bf: List<&2, Char>
  for h: {Laws.lo_next(cs) == False{} : Bool}
  ends(Lex.run(cs, Lex.Lex{Lex.Hi{hi}, bf, []}), Lex.run(cs, Lex.Lex{Lex.Str{}, D2.lone() <> bf, []}))

def hi_lone(cs, hi, bf, h):
  match cs:
    case Nil{}:
      {==}
    case Chr{+uu} <> +tl:
      hi_lone.at(U32.is_eq(uu, 92), uu, tl, hi, bf, {==}, h)

# a string's opening quote, raw characters and \u
law pre_u:
  for +pre: String
  for +rest: String
  for +h_p: {D1.raw_ok(String.to_list(pre)) == True{} : Bool}
  {Lex.run(String.to_list("\"" ++ pre ++ SCon{'\\', SCon{'u', rest}}), Lex.Lex{Lex.Idle{}, [],
    []}) == Lex.run(String.to_list(rest), Lex.Lex{Lex.Uni{3n, 0}, List.reverse.go(&2, Char, String.to_list(pre), []),
    []}) : Lex.Lex}

def pre_u(pre, rest, h_p):
  Equal.trans(Lex.Lex, Lex.run(String.to_list("\"" ++ pre ++ SCon{'\\', SCon{'u', rest}}), Lex.Lex{Lex.Idle{}, [],
    []}), Lex.run(String.to_list(pre ++ SCon{'\\', SCon{'u', rest}}), Lex.Lex{Lex.Str{}, [], []}),
    Lex.run(String.to_list(rest), Lex.Lex{Lex.Uni{3n, 0}, List.reverse.go(&2, Char, String.to_list(pre), []), []}),
    M8.seq("\"", pre ++ SCon{'\\', SCon{'u', rest}}, Lex.Lex{Lex.Idle{}, [], []}, Lex.Lex{Lex.Str{}, [], []}, {==}),
    M8.seq(pre, SCon{'\\', SCon{'u', rest}}, Lex.Lex{Lex.Str{}, [], []}, Lex.Lex{Lex.Str{}, List.reverse.go(&2, Char,
    String.to_list(pre), []), []}, M8.lex_raw(String.to_list(pre), h_p, [], [])))

def Laws.esc_u_bad(pre, rest, h_p, h_x, h_s):
  %Rd.told("\"" ++ pre ++ SCon{'\\', SCon{'u', rest}}) : {_ == None{} : Maybe<&2, V.Json>}
  M4.lex_none("\"" ++ pre ++ SCon{'\\', SCon{'u', rest}}, h_s, Equal.trans(Bool,
    M4.has_bad(Lex.finish(Lex.run(String.to_list("\"" ++ pre ++ SCon{'\\', SCon{'u', rest}}), Lex.Lex{Lex.Idle{}, [],
    []}))), M4.has_bad(Lex.finish(Lex.run(String.to_list(rest), Lex.Lex{Lex.Uni{3n, 0}, List.reverse.go(&2, Char,
    String.to_list(pre), []), []}))), True{}, Equal.cong(Lex.Lex, Bool, zz => M4.has_bad(Lex.finish(zz)),
    Lex.run(String.to_list("\"" ++ pre ++ SCon{'\\', SCon{'u', rest}}), Lex.Lex{Lex.Idle{}, [], []}),
    Lex.run(String.to_list(rest), Lex.Lex{Lex.Uni{3n, 0}, List.reverse.go(&2, Char, String.to_list(pre), []), []}),
    pre_u(pre, rest, h_p)), uni_rej(String.to_list(rest), 3n, 0, List.reverse.go(&2, Char, String.to_list(pre), []),
    h_x)))

# a string's characters, last first
def rchars(ss: String) -> List<&2, Char>:
  List.reverse.go(&2, Char, String.to_list(ss), [])

# a \u escape is as long as \ufffd, so a text stays as short with either
law short_as:
  for +pre: String
  for +aa: Char
  for +bb: Char
  for +cc: Char
  for +dd: Char
  for +rest: String
  for +nn: U32
  {D1.bounded(pre ++ SCon{'\\', SCon{'u', SCon{aa, SCon{bb, SCon{cc, SCon{dd, rest}}}}}}, nn) ==
    D1.bounded(pre ++ "\\ufffd" ++ rest, nn) : Bool}

def short_as(pre, aa, bb, cc, dd, rest, nn):
  match pre:
    case SNil{}:
      {==}
    case SCon{_, +tl}:
      Equal.cong(Bool, Bool, zz => Bool.and(Bool.not(U32.is_zero(nn)), zz), D1.bounded(tl ++ SCon{'\\', SCon{'u',
        SCon{aa, SCon{bb, SCon{cc, SCon{dd, rest}}}}}}, U32.sub(nn, 1)), D1.bounded(tl ++ "\\ufffd" ++ rest,
        U32.sub(nn, 1)), short_as(tl, aa, bb, cc, dd, rest, U32.sub(nn, 1)))

# a parse, its spans read out, is the parser on the character lexer's tokens
def parse_as(+toks: List<&2, Lex.Tok>) -> Maybe<&2, V.Json>:
  Parse.finish(Parse.run(M5.dens(toks), Parse.P{False{}, None{}, Nil{}}))

# parse by the character lexer
law parse_lex:
  for +txt: String
  for h_s: {D1.short(txt) == True{} : Bool}
  {D1.own_m(Ezjson.parse(txt)) == parse_as(Lex.finish(Lex.run(String.to_list(txt), Lex.Lex{Lex.Idle{}, [],
    []}))) : Maybe<&2, V.Json>}

def parse_lex(txt, h_s):
  %Rd.told(txt) : {D1.own_m(_) == parse_as(Lex.finish(Lex.run(String.to_list(txt), Lex.Lex{Lex.Idle{}, [], []}))) :
    Maybe<&2, V.Json>}
  +from = {Parse.P{False{}, None{}, Nil{}} : Parse.P}
  +toks = {Lex.finish(Lex.run(String.to_list(txt), Lex.Lex{Lex.Idle{}, [], []})) : List<&2, Lex.Tok>}
  Equal.trans(Maybe<&2, V.Json>, D1.own_m(Parse.parse(txt)), Parse.finish(M7.ownp(Parse.run(Lex.tokens(txt), from))),
    parse_as(toks), M7.fin_own(Parse.run(Lex.tokens(txt), from)),
    Equal.trans(Maybe<&2, V.Json>, Parse.finish(M7.ownp(Parse.run(Lex.tokens(txt), from))),
      Parse.finish(Parse.run(M5.dens(Lex.tokens(txt)), from)), parse_as(toks),
      Equal.cong(Parse.P, Maybe<&2, V.Json>, zz => Parse.finish(zz), M7.ownp(Parse.run(Lex.tokens(txt), from)),
        Parse.run(M5.dens(Lex.tokens(txt)), from), M7.run_own(Lex.tokens(txt), from)),
      Equal.cong(List<&2, Lex.Tok>, Maybe<&2, V.Json>, zz => Parse.finish(Parse.run(zz, from)),
        M5.dens(Lex.tokens(txt)), M5.dens(toks), {==})))

# the character lexer's tokens for a string that starts with raw characters
# and a \u escape
def esc_toks(+pre: String, +aa: Char, +bb: Char, +cc: Char, +dd: Char, +rest: String) -> List<&2, Lex.Tok>:
  Lex.finish(Lex.run(String.to_list("\"" ++ pre ++ SCon{'\\', SCon{'u', SCon{aa, SCon{bb, SCon{cc, SCon{dd,
    rest}}}}}}), Lex.Lex{Lex.Idle{}, [], []}))

# they are what follows the escape's end, by the kind of code point it spells
def esc_run(
  +pre: String,
  +aa: Char,
  +bb: Char,
  +cc: Char,
  +dd: Char,
  +rest: String,
  +h_p: {D1.raw_ok(String.to_list(pre)) == True{} : Bool},
  +h_h: {M3.quad(aa, bb, cc, dd) == True{} : Bool},
  +key: Lex.Sur,
  ek: {Lex.unicode.sur(D2.hex4(aa, bb, cc, dd)) == key : Lex.Sur}
) -> {esc_toks(pre, aa, bb, cc, dd, rest) == Lex.finish(Lex.run(String.to_list(rest),
  Lex.unicode.end.go(D2.hex4(aa, bb, cc, dd), rchars(pre), [], key))) : List<&2, Lex.Tok>}:
  +digits = {SCon{aa, SCon{bb, SCon{cc, SCon{dd, rest}}}} : String}
  +txt = {"\"" ++ pre ++ SCon{'\\', SCon{'u', digits}} : String}
  +from = {Lex.Lex{Lex.Idle{}, [], []} : Lex.Lex}
  +in = {Lex.run(String.to_list(digits), Lex.Lex{Lex.Uni{3n, 0}, rchars(pre), []}) : Lex.Lex}
  +end = {Lex.run(String.to_list(rest), Lex.unicode.end.go(D2.hex4(aa, bb, cc, dd), rchars(pre), [], key)) : Lex.Lex}
  Equal.cong(Lex.Lex, List<&2, Lex.Tok>, zz => Lex.finish(zz), Lex.run(String.to_list(txt), from), end,
    Equal.trans(Lex.Lex, Lex.run(String.to_list(txt), from), in, end, pre_u(pre, digits, h_p),
      M9.uni_run(aa, bb, cc, dd, h_h, key, ek, rest, rchars(pre))))

# a \u escape after which the lexer ends as after U+FFFD parses as \ufffd does
law lone_parse:
  for +pre: String
  for +aa: Char
  for +bb: Char
  for +cc: Char
  for +dd: Char
  for +rest: String
  for +h_p: {D1.raw_ok(String.to_list(pre)) == True{} : Bool}
  for +h_h: {M3.quad(aa, bb, cc, dd) == True{} : Bool}
  for +key: Lex.Sur
  for ek: {Lex.unicode.sur(D2.hex4(aa, bb, cc, dd)) == key : Lex.Sur}
  for hb: ends(Lex.run(String.to_list(rest), Lex.unicode.end.go(D2.hex4(aa, bb, cc, dd), rchars(pre), [], key)),
      Lex.run(String.to_list(rest), Lex.Lex{Lex.Str{}, D2.lone() <> rchars(pre), []}))
  for +h_s: {D1.short("\"" ++ pre ++ SCon{'\\', SCon{'u', SCon{aa, SCon{bb, SCon{cc, SCon{dd,
    rest}}}}}}) == True{} : Bool}
  {D1.own_m(Ezjson.parse("\"" ++ pre ++ SCon{'\\', SCon{'u', SCon{aa, SCon{bb, SCon{cc, SCon{dd, rest}}}}}})) ==
    D1.own_m(Ezjson.parse("\"" ++ pre ++ "\\ufffd" ++ rest)) : Maybe<&2, V.Json>}

def lone_parse(pre, aa, bb, cc, dd, rest, h_p, h_h, key, ek, hb, h_s):
  +t1 = {"\"" ++ pre ++ SCon{'\\', SCon{'u', SCon{aa, SCon{bb, SCon{cc, SCon{dd, rest}}}}}} : String}
  +t2 = {"\"" ++ pre ++ "\\ufffd" ++ rest : String}
  +k1 = {esc_toks(pre, aa, bb, cc, dd, rest) : List<&2, Lex.Tok>}
  +k2 = {esc_toks(pre, 'f', 'f', 'f', 'd', rest) : List<&2, Lex.Tok>}
  +e1 = {Lex.finish(Lex.run(String.to_list(rest), Lex.unicode.end.go(D2.hex4(aa, bb, cc, dd), rchars(pre), [],
    key))) : List<&2, Lex.Tok>}
  +e2 = {Lex.finish(Lex.run(String.to_list(rest), Lex.Lex{Lex.Str{}, D2.lone() <> rchars(pre), []}))
    : List<&2, Lex.Tok>}
  h2 = Equal.trans(Bool, D1.short(t2), D1.short(t1), True{}, Equal.sym(Bool, D1.short(t1), D1.short(t2),
    short_as("\"" ++ pre, aa, bb, cc, dd, rest, 4294967295)), h_s)
  Equal.trans(Maybe<&2, V.Json>, D1.own_m(Ezjson.parse(t1)), parse_as(k1), D1.own_m(Ezjson.parse(t2)),
    parse_lex(t1, h_s),
    Equal.trans(Maybe<&2, V.Json>, parse_as(k1), parse_as(k2), D1.own_m(Ezjson.parse(t2)),
      Equal.cong(List<&2, Lex.Tok>, Maybe<&2, V.Json>, zz => parse_as(zz), k1, k2,
        Equal.trans(List<&2, Lex.Tok>, k1, e1, k2, esc_run(pre, aa, bb, cc, dd, rest, h_p, h_h, key, ek),
          Equal.trans(List<&2, Lex.Tok>, e1, e2, k2, hb, Equal.sym(List<&2, Lex.Tok>, k2, e2,
            esc_run(pre, 'f', 'f', 'f', 'd', rest, h_p, {==}, Lex.SOk{}, {==}))))),
      Equal.sym(Maybe<&2, V.Json>, D1.own_m(Ezjson.parse(t2)), parse_as(k2), parse_lex(t2, h2))))

def Laws.esc_lo_lone(pre, aa, bb, cc, dd, rest, h_p, h_h, h_lo, h_s):
  lone_parse(pre, aa, bb, cc, dd, rest, h_p, h_h, Lex.SLo{}, M3.sur_lo(D2.hex4(aa, bb, cc, dd), h_lo), {==}, h_s)

def Laws.esc_hi_lone(pre, aa, bb, cc, dd, rest, h_p, h_h, h_hi, h_n, h_s):
  lone_parse(pre, aa, bb, cc, dd, rest, h_p, h_h, Lex.SHi{}, M3.sur_hi(D2.hex4(aa, bb, cc, dd), h_hi),
    hi_lone(String.to_list(rest), D2.hex4(aa, bb, cc, dd), rchars(pre), h_n), h_s)
