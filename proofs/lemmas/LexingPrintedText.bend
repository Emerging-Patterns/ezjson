# the character lexer on printed text: escapes, controls, quotes, values
import Base
import ../../src/value.bend as V
import ../../src/lex.bend as Lex
import ../../src/print.bend as Print
import ./PlainPrint.bend as Plain
import ../../laws/NumOkIsNumberRule.bend as L1
import ../../laws/defs/CursorAndNumberRules.bend as D1
import ../../laws/defs/GrammarDerivations.bend as D2
import ./ArrayLength.bend as M1
import ./ControlEscapes.bend as M8
import ./DenseTokens.bend as M2
import ./LexemeOrder.bend as M3
import ./LexerPunctuation.bend as M4
import ./NumberDigits.bend as M5
import ./StringTokens.bend as M6
import ./WellFormedCells.bend as M7
import ../../src/facts/words.bend as Words

# the lexer on characters named two ways
law run_as:
  for +aa: List<&2, Char>
  for +bb: List<&2, Char>
  for +st: Lex.Lex
  for +out: Lex.Lex
  for ea: {aa == bb : List<&2, Char>}
  for eb: {Lex.run(bb, st) == out : Lex.Lex}
  {Lex.run(aa, st) == out : Lex.Lex}

def run_as(aa, bb, st, out, ea, eb):
  %eb : {Lex.run(aa, st) == _ : Lex.Lex}
  %ea : {Lex.run(aa, st) == Lex.run(_, st) : Lex.Lex}
  {==}

# the lexer reads a \u00XX escape of two hex digits that spell no surrogate
def lex_ctl.go(
  +dh: Char,
  +dl: Char,
  +uu: U32,
  hh: {D2.hexd(dh) == True{} : Bool},
  hl: {D2.hexd(dl) == True{} : Bool},
  hv: {D2.hex4('0', '0', dh, dl) == uu : U32},
  hs: {Lex.unicode.sur(uu) == Lex.SOk{} : Lex.Sur},
  +buf: List<&2, Char>,
  +toks: List<&2, Lex.Tok>
) -> {Lex.run(['\\', 'u', '0', '0', dh, dl], Lex.Lex{Lex.Str{}, buf, toks}) ==
  Lex.Lex{Lex.Str{}, Chr{uu} <> buf, toks} : Lex.Lex}:
  +a0 = {D2.hex.acc(D2.hex.acc(0, '0'), '0') : U32}
  +out = {Lex.Lex{Lex.Str{}, Chr{uu} <> buf, toks} : Lex.Lex}
  %Equal.sym(Bool, D2.hexd(dh), True{}, hh) :
    {Lex.feed(dl, Lex.unicode.go(1n, a0, dh, buf, toks, _)) == out : Lex.Lex}
  %Equal.sym(Bool, D2.hexd(dl), True{}, hl) :
    {Lex.unicode.go(0n, D2.hex.acc(a0, dh), dl, buf, toks, _) == out : Lex.Lex}
  %Equal.sym(U32, D2.hex4('0', '0', dh, dl), uu, hv) : {Lex.unicode.end(_, buf, toks) == out : Lex.Lex}
  %Equal.sym(Lex.Sur, Lex.unicode.sur(uu), Lex.SOk{}, hs) : {Lex.unicode.end.go(uu, buf, toks, _) == out : Lex.Lex}
  {==}

# a code point below U+0020, written as \u00XX, reads back as itself
law lex_ctl:
  for +uu: U32
  for +h_lt: {U32.is_lt(uu, 32) == True{} : Bool}
  for +buf: List<&2, Char>
  for +toks: List<&2, Lex.Tok>
  {Lex.run(String.to_list(Print.escape.u(uu)), Lex.Lex{Lex.Str{}, buf, toks}) ==
    Lex.Lex{Lex.Str{}, Chr{uu} <> buf, toks} : Lex.Lex}

def lex_ctl(uu, h_lt, buf, toks):
  +dh = {Print.escape.nib(U32.div(uu, 16)) : Char}
  +dl = {Print.escape.nib(U32.mod(uu, 16)) : Char}
  run_as(String.to_list(Print.escape.u(uu)), ['\\', 'u', '0', '0', dh, dl], Lex.Lex{Lex.Str{}, buf, toks},
    Lex.Lex{Lex.Str{}, Chr{uu} <> buf, toks}, {==}, lex_ctl.go(dh, dl, uu, M8.ctl.hi(uu, h_lt), M8.ctl.lo(uu, h_lt),
    M8.ctl.val(uu, h_lt), M8.ctl.sur(uu, h_lt), buf, toks))

# an escape's text, which the lexer reads as the code point its test names
law esc_as:
  for +txt: String
  for +esc: String
  for +uu: U32
  for +cp: U32
  for +buf: List<&2, Char>
  for +toks: List<&2, Lex.Tok>
  for et: {txt == esc : String}
  for eu: {uu == cp : U32}
  for er: {Lex.run(String.to_list(esc), Lex.Lex{Lex.Str{}, buf, toks}) == Lex.Lex{Lex.Str{}, Chr{cp} <> buf,
    toks} : Lex.Lex}
  {Lex.run(String.to_list(txt), Lex.Lex{Lex.Str{}, buf, toks}) == Lex.Lex{Lex.Str{}, Chr{uu} <> buf, toks} : Lex.Lex}

def esc_as(txt, esc, uu, cp, buf, toks, et, eu, er):
  +st = {Lex.Lex{Lex.Str{}, buf, toks} : Lex.Lex}
  %Equal.sym(U32, uu, cp, eu) : {Lex.run(String.to_list(txt), st) == Lex.Lex{Lex.Str{}, Chr{_} <> buf, toks} : Lex.Lex}
  %er : {Lex.run(String.to_list(txt), st) == _ : Lex.Lex}
  %et : {Lex.run(String.to_list(txt), st) == Lex.run(String.to_list(_), st) : Lex.Lex}
  {==}

# escape.plain's answer, with each of its tests named, read back
law lex_plain:
  for b34: Bool
  for b92: Bool
  for b8: Bool
  for b12: Bool
  for b10: Bool
  for b13: Bool
  for b9: Bool
  for ct: Bool
  for +uu: U32
  for e34: {U32.is_eq(uu, 34) == b34 : Bool}
  for e92: {U32.is_eq(uu, 92) == b92 : Bool}
  for e8: {U32.is_eq(uu, 8) == b8 : Bool}
  for e12: {U32.is_eq(uu, 12) == b12 : Bool}
  for e10: {U32.is_eq(uu, 10) == b10 : Bool}
  for e13: {U32.is_eq(uu, 13) == b13 : Bool}
  for e9: {U32.is_eq(uu, 9) == b9 : Bool}
  for ect: {U32.is_lt(uu, 32) == ct : Bool}
  for +txt: String
  for et: {txt == Bool.pick(String, b34, "\\\"", Bool.pick(String, b92, "\\\\", Bool.pick(String, b8, "\\b",
    Bool.pick(String, b12, "\\f", Bool.pick(String, b10, "\\n", Bool.pick(String, b13, "\\r", Bool.pick(String, b9,
    "\\t", Print.escape.rest.go(uu, Chr{uu}, ct)))))))) : String}
  for +buf: List<&2, Char>
  for +toks: List<&2, Lex.Tok>
  {Lex.run(String.to_list(txt), Lex.Lex{Lex.Str{}, buf, toks}) == Lex.Lex{Lex.Str{}, Chr{uu} <> buf, toks} : Lex.Lex}

def lex_plain(b34, b92, b8, b12, b10, b13, b9, ct, uu, e34, e92, e8, e12, e10, e13, e9, ect, txt, et, buf, toks):
  match b34:
    case True{}:
      esc_as(txt, "\\\"", uu, 34, buf, toks, et, Words.ueq(uu, 34, e34), {==})
    case False{}:
      match b92:
        case True{}:
          esc_as(txt, "\\\\", uu, 92, buf, toks, et, Words.ueq(uu, 92, e92), {==})
        case False{}:
          match b8:
            case True{}:
              esc_as(txt, "\\b", uu, 8, buf, toks, et, Words.ueq(uu, 8, e8), {==})
            case False{}:
              match b12:
                case True{}:
                  esc_as(txt, "\\f", uu, 12, buf, toks, et, Words.ueq(uu, 12, e12), {==})
                case False{}:
                  match b10:
                    case True{}:
                      esc_as(txt, "\\n", uu, 10, buf, toks, et, Words.ueq(uu, 10, e10), {==})
                    case False{}:
                      match b13:
                        case True{}:
                          esc_as(txt, "\\r", uu, 13, buf, toks, et, Words.ueq(uu, 13, e13), {==})
                        case False{}:
                          match b9:
                            case True{}:
                              esc_as(txt, "\\t", uu, 9, buf, toks, et, Words.ueq(uu, 9, e9), {==})
                            case False{}:
                              match ct:
                                case True{}:
                                  esc_as(txt, Print.escape.u(uu), uu, uu, buf, toks, et, {==}, lex_ctl(uu, ect, buf,
                                    toks))
                                case False{}:
                                  esc_as(txt, SCon{Chr{uu}, ""}, uu, uu, buf, toks, et, {==}, Equal.trans(Lex.Lex,
                                    Lex.feed(Chr{uu}, Lex.Lex{Lex.Str{}, buf, toks}),
                                      Lex.step(Lex.Str{}, Lex.classify(Chr{uu}), Chr{uu}, buf,
                                        toks), Lex.Lex{Lex.Str{}, Chr{uu} <> buf, toks},
                                      M3.feed_as(Chr{uu}, Lex.Str{}, buf, toks, Lex.classify(Chr{uu}), {==}),
                                      M6.str_other(Lex.classify(Chr{uu}), uu, {==}, e34, e92, ect, buf, toks)))

# the characters, fixed, reversed onto buf
def fix_rev(cs: List<&2, Char>, buf: List<&2, Char>) -> List<&2, Char>:
  match cs:
    case Nil{}:
      buf
    case Con{hd, tl}:
      fix_rev(tl, M3.fix(hd) <> buf)

# one character's escape, once it is known whether it is a scalar value
law lex_sc:
  for sc: Bool
  for +uu: U32
  for +buf: List<&2, Char>
  for +toks: List<&2, Lex.Tok>
  {Lex.run(String.to_list(Print.escape.scalar(uu, Chr{uu}, sc)), Lex.Lex{Lex.Str{}, buf, toks}) ==
    Lex.Lex{Lex.Str{}, Bool.pick(Char, sc, Chr{uu}, Chr{65533}) <> buf, toks} : Lex.Lex}

def lex_sc(sc, uu, buf, toks):
  match sc:
    case True{}:
      lex_plain(U32.is_eq(uu, 34), U32.is_eq(uu, 92), U32.is_eq(uu, 8), U32.is_eq(uu, 12), U32.is_eq(uu, 10),
        U32.is_eq(uu, 13), U32.is_eq(uu, 9), U32.is_lt(uu, 32), uu, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==},
        Print.escape.scalar(uu, Chr{uu}, True{}), {==}, buf, toks)
    case False{}:
      {==}

# inside a string, a character print escapes reads back fixed
law lex_char:
  for +ch: Char
  for buf: List<&2, Char>
  for toks: List<&2, Lex.Tok>
  {Lex.run(String.to_list(Print.escape.char(ch)), Lex.Lex{Lex.Str{}, buf, toks}) ==
    Lex.Lex{Lex.Str{}, M3.fix(ch) <> buf, toks} : Lex.Lex}

def lex_char(ch, buf, toks):
  match ch:
    case Chr{+uu}:
      lex_sc(Print.scalar(uu), uu, buf, toks)

# inside a string, print's escape of the characters reads back fixed
law lex_esc:
  for +cs: List<&2, Char>
  for +buf: List<&2, Char>
  for +toks: List<&2, Lex.Tok>
  {Lex.run(String.to_list(Plain.escape(cs)), Lex.Lex{Lex.Str{}, buf, toks}) ==
    Lex.Lex{Lex.Str{}, fix_rev(cs, buf), toks} : Lex.Lex}

def lex_esc(cs, buf, toks):
  match cs:
    case Nil{}:
      {==}
    case Con{+hd, +tl}:
      Equal.trans(Lex.Lex,
        Lex.run(String.to_list(Print.escape.char(hd) ++ Plain.escape(tl)), Lex.Lex{Lex.Str{}, buf, toks}),
        Lex.run(String.to_list(Plain.escape(tl)), Lex.Lex{Lex.Str{}, M3.fix(hd) <> buf, toks}),
        Lex.Lex{Lex.Str{}, fix_rev(tl, M3.fix(hd) <> buf), toks},
        Equal.trans(Lex.Lex,
          Lex.run(String.to_list(Print.escape.char(hd) ++ Plain.escape(tl)), Lex.Lex{Lex.Str{}, buf, toks}),
          Lex.run(String.to_list(Plain.escape(tl)), Lex.run(String.to_list(Print.escape.char(hd)),
            Lex.Lex{Lex.Str{}, buf, toks})),
          Lex.run(String.to_list(Plain.escape(tl)), Lex.Lex{Lex.Str{}, M3.fix(hd) <> buf, toks}),
          M6.run_app(Print.escape.char(hd), Plain.escape(tl), Lex.Lex{Lex.Str{}, buf, toks}),
          Equal.cong(Lex.Lex, Lex.Lex, xx => Lex.run(String.to_list(Plain.escape(tl)), xx),
            Lex.run(String.to_list(Print.escape.char(hd)), Lex.Lex{Lex.Str{}, buf, toks}),
            Lex.Lex{Lex.Str{}, M3.fix(hd) <> buf, toks}, lex_char(hd, buf, toks))),
        lex_esc(tl, M3.fix(hd) <> buf, toks))

# a buffer of fixed characters, read back
law text_fix:
  for +cs: List<&2, Char>
  for +buf: List<&2, Char>
  for +acc: String
  {Lex.text.go(fix_rev(cs, buf), acc) == Lex.text.go(buf, M3.fixs(cs) ++ acc) : String}

def text_fix(cs, buf, acc):
  match cs:
    case Nil{}:
      {==}
    case Con{+hd, +tl}:
      text_fix(tl, M3.fix(hd) <> buf, acc)

# a quoted string, from between tokens, reads back as one string token of its
# characters, fixed
law lex_quote:
  for +txt: String
  for +toks: List<&2, Lex.Tok>
  {Lex.run(String.to_list(Plain.quote(txt)), Lex.Lex{Lex.Idle{}, [], toks}) ==
    Lex.Lex{Lex.Idle{}, [], Lex.TStr{M3.fixs(String.to_list(txt))} <> toks} : Lex.Lex}

def lex_quote(txt, toks):
  +cs = String.to_list(txt)
  +ee = Plain.escape(cs)
  +fr = fix_rev(cs, [])
  Equal.trans(Lex.Lex,
    Lex.run(String.to_list("\"" ++ ee ++ "\""), Lex.Lex{Lex.Idle{}, [], toks}),
    Lex.run(String.to_list("\""), Lex.Lex{Lex.Str{}, fr, toks}),
    Lex.Lex{Lex.Idle{}, [], Lex.TStr{M3.fixs(cs)} <> toks},
    Equal.trans(Lex.Lex,
      Lex.run(String.to_list("\"" ++ ee ++ "\""), Lex.Lex{Lex.Idle{}, [], toks}),
      Lex.run(String.to_list(ee ++ "\""), Lex.Lex{Lex.Str{}, [], toks}),
      Lex.run(String.to_list("\""), Lex.Lex{Lex.Str{}, fr, toks}),
      M6.run_app("\"", ee ++ "\"", Lex.Lex{Lex.Idle{}, [], toks}),
      Equal.trans(Lex.Lex,
        Lex.run(String.to_list(ee ++ "\""), Lex.Lex{Lex.Str{}, [], toks}),
        Lex.run(String.to_list("\""), Lex.run(String.to_list(ee), Lex.Lex{Lex.Str{}, [], toks})),
        Lex.run(String.to_list("\""), Lex.Lex{Lex.Str{}, fr, toks}),
        M6.run_app(ee, "\"", Lex.Lex{Lex.Str{}, [], toks}),
        Equal.cong(Lex.Lex, Lex.Lex, xx => Lex.run(String.to_list("\""), xx), Lex.run(String.to_list(ee),
          Lex.Lex{Lex.Str{}, [], toks}),
          Lex.Lex{Lex.Str{}, fr, toks}, lex_esc(cs, [], toks)))),
    Equal.cong(String, Lex.Lex, xx => Lex.Lex{Lex.Idle{}, [], Lex.TStr{xx} <> toks}, Lex.text(fr), M3.fixs(cs),
      Equal.trans(String, Lex.text.go(fr, ""), M3.fixs(cs) ++ "", M3.fixs(cs), text_fix(cs, [], ""),
        M3.append_nil(M3.fixs(cs)))))

# the lexer with nothing pending and the tokens so far
def idle(toks: List<&2, Lex.Tok>) -> Lex.Lex:
  Lex.Lex{Lex.Idle{}, [], toks}

# what lexp says of a value by its shape: a value's text leads to pend; an
# array's or object's cells, then the closing bracket, push their tokens
def lg(+val: V.Json, sh: V.Shape, +acc: List<&2, Lex.Tok>) -> Type:
  match sh:
    case V.WVal{}:
      {Lex.run(String.to_list(Plain.print(val)), idle(acc)) == M4.pend(val, acc) : Lex.Lex}
    case V.WArr{}:
      {Lex.run(String.to_list("]"), Lex.run(String.to_list(Plain.print(val)), idle(acc))) ==
        idle(Lex.TCloseArr{} <> List.reverse.go(&2, Lex.Tok, M3.tj(val, V.WArr{}), acc)) : Lex.Lex}
    case V.WObj{}:
      {Lex.run(String.to_list("}"), Lex.run(String.to_list(Plain.print(val)), idle(acc))) ==
        idle(Lex.TCloseObj{} <> List.reverse.go(&2, Lex.Tok, M3.tj(val, V.WObj{}), acc)) : Lex.Lex}

# lexp for a value printed as a literal name
def lexp_word(
  +val: V.Json,
  +w: String,
  ew: {w == Plain.print(val) : String},
  h_w: {D1.lit_or_num(w) == True{} : Bool},
  +acc: List<&2, Lex.Tok>,
  ep: {Lex.Lex{Lex.Word{}, List.reverse.go(&2, Char, String.to_list(w), []), acc} == M4.pend(val, acc) : Lex.Lex}
) -> lg(val, V.WVal{}, acc):
  %ew : {Lex.run(String.to_list(_), idle(acc)) == M4.pend(val, acc) : Lex.Lex}
  Equal.trans(Lex.Lex, Lex.run(String.to_list(w), idle(acc)),
    Lex.Lex{Lex.Word{}, List.reverse.go(&2, Char, String.to_list(w), []), acc}, M4.pend(val, acc),
    M2.lex_lon(w, h_w, acc), ep)

# lexp for a boolean
law lexp_bool:
  for bb: Bool
  for +acc: List<&2, Lex.Tok>
  lg(V.JBool{bb}, V.WVal{}, acc)

def lexp_bool(bb, acc):
  match bb:
    case True{}:
      lexp_word(V.JBool{True{}}, "true", {==}, {==}, acc, {==})
    case False{}:
      lexp_word(V.JBool{False{}}, "false", {==}, {==}, acc, {==})

# the tokens so far once a member's key and colon are read
def keyed(kk: String, acc: List<&2, Lex.Tok>) -> List<&2, Lex.Tok>:
  Lex.TColon{} <> Lex.TStr{M3.fixs(String.to_list(kk))} <> acc

# and once a cell's value and the comma after it are
def comma(val: V.Json, acc: List<&2, Lex.Tok>) -> List<&2, Lex.Tok>:
  Lex.TComma{} <> List.reverse.go(&2, Lex.Tok, M3.tj(val, V.WVal{}), acc)

# a value's text before a comma and the rest
def comma_text(val: V.Json, rest: String) -> String:
  Plain.print(val) ++ ("," ++ rest)

# their tokens
def comma_toks(val: V.Json, rest: List<&2, Lex.Tok>) -> List<&2, Lex.Tok>:
  List.append(&2, Lex.Tok, M3.tj(val, V.WVal{}), Lex.TComma{} <> rest)

# a key's text before a colon and the rest
def key_text(kk: String, rest: String) -> String:
  Plain.quote(kk) ++ (":" ++ rest)

# their tokens
def key_toks(kk: String, rest: List<&2, Lex.Tok>) -> List<&2, Lex.Tok>:
  Lex.TStr{M3.fixs(String.to_list(kk))} <> Lex.TColon{} <> rest

# a key and its colon, read before the rest of the text
def key_read(
  +kk: String,
  +rest: String,
  +acc: List<&2, Lex.Tok>
) -> {Lex.run(String.to_list(key_text(kk, rest)), idle(acc)) ==
  Lex.run(String.to_list(rest), idle(keyed(kk, acc))) : Lex.Lex}:
  +mid = {idle(Lex.TStr{M3.fixs(String.to_list(kk))} <> acc) : Lex.Lex}
  Equal.trans(Lex.Lex, Lex.run(String.to_list(key_text(kk, rest)), idle(acc)),
    Lex.run(String.to_list(":" ++ rest), mid), Lex.run(String.to_list(rest), idle(keyed(kk, acc))),
    M6.seq(Plain.quote(kk), ":" ++ rest, idle(acc), mid, lex_quote(kk, acc)),
    M6.seq(":", rest, mid, idle(keyed(kk, acc)), {==}))

# a value and the comma after it, read before the rest of the text
def comma_read(
  +val: V.Json,
  +rest: String,
  +acc: List<&2, Lex.Tok>,
  ev: lg(val, V.WVal{}, acc)
) -> {Lex.run(String.to_list(comma_text(val, rest)), idle(acc)) ==
  Lex.run(String.to_list(rest), idle(comma(val, acc))) : Lex.Lex}:
  Equal.trans(Lex.Lex, Lex.run(String.to_list(comma_text(val, rest)), idle(acc)),
    Lex.run(String.to_list("," ++ rest), M4.pend(val, acc)), Lex.run(String.to_list(rest), idle(comma(val, acc))),
    M6.seq(Plain.print(val), "," ++ rest, idle(acc), M4.pend(val, acc), ev),
    M6.seq(",", rest, M4.pend(val, acc), idle(comma(val, acc)), M4.close(val, ',', Lex.TComma{}, {==}, acc)))

# lexp for an array cell before another: ep and et say how its text and its
# tokens are made of the two cells'
def lexp_cons.go(
  +tl: V.Json,
  +hd: V.Json,
  +acc: List<&2, Lex.Tok>,
  ep: {Plain.print(V.JCons{hd, tl}) == comma_text(hd, Plain.print(tl)) : String},
  et: {M3.tj(V.JCons{hd, tl}, V.WArr{}) == comma_toks(hd, M3.tj(tl, V.WArr{})) : List<&2, Lex.Tok>},
  ih_hd: lg(hd, V.WVal{}, acc),
  ih_tl: lg(tl, V.WArr{}, comma(hd, acc))
) -> lg(V.JCons{hd, tl}, V.WArr{}, acc):
  +txt = {comma_text(hd, Plain.print(tl)) : String}
  +tks = {comma_toks(hd, M3.tj(tl, V.WArr{})) : List<&2, Lex.Tok>}
  %Equal.sym(String, Plain.print(V.JCons{hd, tl}), txt, ep) :
    {Lex.run(String.to_list("]"), Lex.run(String.to_list(_), idle(acc))) ==
      idle(Lex.TCloseArr{} <> List.reverse.go(&2, Lex.Tok, M3.tj(V.JCons{hd, tl}, V.WArr{}), acc)) : Lex.Lex}
  %Equal.sym(List<&2, Lex.Tok>, M3.tj(V.JCons{hd, tl}, V.WArr{}), tks, et) :
    {Lex.run(String.to_list("]"), Lex.run(String.to_list(txt), idle(acc))) ==
      idle(Lex.TCloseArr{} <> List.reverse.go(&2, Lex.Tok, _, acc)) : Lex.Lex}
  %Equal.sym(List<&2, Lex.Tok>, List.reverse.go(&2, Lex.Tok, tks, acc),
    List.reverse.go(&2, Lex.Tok, M3.tj(tl, V.WArr{}), comma(hd, acc)),
    M7.rev_app(M3.tj(hd, V.WVal{}), Lex.TComma{} <> M3.tj(tl, V.WArr{}), acc)) :
    {Lex.run(String.to_list("]"), Lex.run(String.to_list(txt), idle(acc))) == idle(Lex.TCloseArr{} <> _) : Lex.Lex}
  %Equal.sym(Lex.Lex, Lex.run(String.to_list(txt), idle(acc)),
    Lex.run(String.to_list(Plain.print(tl)), idle(comma(hd, acc))),
    comma_read(hd, Plain.print(tl), acc, ih_hd)) : {Lex.run(String.to_list("]"), _) ==
      idle(Lex.TCloseArr{} <> List.reverse.go(&2, Lex.Tok, M3.tj(tl, V.WArr{}), comma(hd, acc))) : Lex.Lex}
  ih_tl

# lexp for an array cell, by what follows it
law lexp_cons:
  for tl: V.Json
  for +hd: V.Json
  for +acc: List<&2, Lex.Tok>
  for ih_hd: lg(hd, V.WVal{}, acc)
  for ih_tl: lg(tl, V.WArr{}, comma(hd, acc))
  lg(V.JCons{hd, tl}, V.WArr{}, acc)

def lexp_cons(tl, hd, acc, ih_hd, ih_tl):
  match tl:
    case V.JNil{}:
      %Equal.sym(Lex.Lex, Lex.run(String.to_list(Plain.print(hd)), idle(acc)), M4.pend(hd, acc), ih_hd) :
        {Lex.run(String.to_list("]"), _) ==
          idle(Lex.TCloseArr{} <> List.reverse.go(&2, Lex.Tok, M3.tj(hd, V.WVal{}), acc)) : Lex.Lex}
      M4.close(hd, ']', Lex.TCloseArr{}, {==}, acc)
    case V.JNull{}:
      lexp_cons.go(V.JNull{}, hd, acc, {==}, {==}, ih_hd, ih_tl)
    case V.JBool{+t1}:
      lexp_cons.go(V.JBool{t1}, hd, acc, {==}, {==}, ih_hd, ih_tl)
    case V.JNum{+t1}:
      lexp_cons.go(V.JNum{t1}, hd, acc, {==}, {==}, ih_hd, ih_tl)
    case V.JStr{+t1}:
      lexp_cons.go(V.JStr{t1}, hd, acc, {==}, {==}, ih_hd, ih_tl)
    case V.JArr{+t1}:
      lexp_cons.go(V.JArr{t1}, hd, acc, {==}, {==}, ih_hd, ih_tl)
    case V.JObj{+t1}:
      lexp_cons.go(V.JObj{t1}, hd, acc, {==}, {==}, ih_hd, ih_tl)
    case V.JCons{+t1, +t2}:
      lexp_cons.go(V.JCons{t1, t2}, hd, acc, {==}, {==}, ih_hd, ih_tl)
    case V.JPair{+t1, +t2, +t3}:
      lexp_cons.go(V.JPair{t1, t2, t3}, hd, acc, {==}, {==}, ih_hd, ih_tl)
    case V.JSpan{+t1, +t2}:
      lexp_cons.go(V.JSpan{t1, t2}, hd, acc, {==}, {==}, ih_hd, ih_tl)
    case V.JBind{+t1, +t2, +t3, +t4}:
      lexp_cons.go(V.JBind{t1, t2, t3, t4}, hd, acc, {==}, {==}, ih_hd, ih_tl)

# lexp for a member before another, however the cell keeps its key: ep and et
# say how the cell's text and tokens are made
def lexp_pair.go(
  +cell: V.Json,
  +rr: V.Json,
  +kk: String,
  +vv: V.Json,
  +acc: List<&2, Lex.Tok>,
  ep: {Plain.print(cell) == key_text(kk, comma_text(vv, Plain.print(rr))) : String},
  et: {M3.tj(cell, V.WObj{}) == key_toks(kk, comma_toks(vv, M3.tj(rr, V.WObj{}))) : List<&2, Lex.Tok>},
  ih_v: lg(vv, V.WVal{}, keyed(kk, acc)),
  ih_r: lg(rr, V.WObj{}, comma(vv, keyed(kk, acc)))
) -> lg(cell, V.WObj{}, acc):
  +vt = {comma_text(vv, Plain.print(rr)) : String}
  +tv = {comma_toks(vv, M3.tj(rr, V.WObj{})) : List<&2, Lex.Tok>}
  %Equal.sym(String, Plain.print(cell), key_text(kk, vt), ep) :
    {Lex.run(String.to_list("}"), Lex.run(String.to_list(_), idle(acc))) ==
      idle(Lex.TCloseObj{} <> List.reverse.go(&2, Lex.Tok, M3.tj(cell, V.WObj{}), acc)) : Lex.Lex}
  %Equal.sym(List<&2, Lex.Tok>, M3.tj(cell, V.WObj{}), key_toks(kk, tv), et) :
    {Lex.run(String.to_list("}"), Lex.run(String.to_list(key_text(kk, vt)), idle(acc))) ==
      idle(Lex.TCloseObj{} <> List.reverse.go(&2, Lex.Tok, _, acc)) : Lex.Lex}
  %Equal.sym(List<&2, Lex.Tok>, List.reverse.go(&2, Lex.Tok, tv, keyed(kk, acc)),
    List.reverse.go(&2, Lex.Tok, M3.tj(rr, V.WObj{}), comma(vv, keyed(kk, acc))),
    M7.rev_app(M3.tj(vv, V.WVal{}), Lex.TComma{} <> M3.tj(rr, V.WObj{}), keyed(kk, acc))) :
    {Lex.run(String.to_list("}"), Lex.run(String.to_list(key_text(kk, vt)), idle(acc))) ==
      idle(Lex.TCloseObj{} <> _) : Lex.Lex}
  +ac = {comma(vv, keyed(kk, acc)) : List<&2, Lex.Tok>}
  +out = {idle(Lex.TCloseObj{} <> List.reverse.go(&2, Lex.Tok, M3.tj(rr, V.WObj{}), ac)) : Lex.Lex}
  %Equal.sym(Lex.Lex, Lex.run(String.to_list(key_text(kk, vt)), idle(acc)),
    Lex.run(String.to_list(vt), idle(keyed(kk, acc))), key_read(kk, vt, acc)) :
    {Lex.run(String.to_list("}"), _) == out : Lex.Lex}
  %Equal.sym(Lex.Lex, Lex.run(String.to_list(vt), idle(keyed(kk, acc))),
    Lex.run(String.to_list(Plain.print(rr)), idle(comma(vv, keyed(kk, acc)))),
    comma_read(vv, Plain.print(rr), keyed(kk, acc), ih_v)) : {Lex.run(String.to_list("}"), _) == out : Lex.Lex}
  ih_r

# lexp for the last member
def lexp_pair.last(
  +kk: String,
  +vv: V.Json,
  +acc: List<&2, Lex.Tok>,
  ih_v: lg(vv, V.WVal{}, keyed(kk, acc))
) -> {Lex.run(String.to_list("}"), Lex.run(String.to_list(key_text(kk, Plain.print(vv))), idle(acc))) ==
  idle(Lex.TCloseObj{} <> List.reverse.go(&2, Lex.Tok, M3.tj(vv, V.WVal{}), keyed(kk, acc))) : Lex.Lex}:
  +out = {idle(Lex.TCloseObj{} <> List.reverse.go(&2, Lex.Tok, M3.tj(vv, V.WVal{}), keyed(kk, acc))) : Lex.Lex}
  %Equal.sym(Lex.Lex, Lex.run(String.to_list(key_text(kk, Plain.print(vv))), idle(acc)),
    Lex.run(String.to_list(Plain.print(vv)), idle(keyed(kk, acc))), key_read(kk, Plain.print(vv), acc)) :
    {Lex.run(String.to_list("}"), _) == out : Lex.Lex}
  %Equal.sym(Lex.Lex, Lex.run(String.to_list(Plain.print(vv)), idle(keyed(kk, acc))), M4.pend(vv, keyed(kk, acc)),
    ih_v) : {Lex.run(String.to_list("}"), _) == out : Lex.Lex}
  M4.close(vv, '}', Lex.TCloseObj{}, {==}, keyed(kk, acc))

# lexp for an object cell, by what follows it
law lexp_pair:
  for rr: V.Json
  for +kk: String
  for +vv: V.Json
  for +acc: List<&2, Lex.Tok>
  for ih_v: lg(vv, V.WVal{}, keyed(kk, acc))
  for ih_r: lg(rr, V.WObj{}, comma(vv, keyed(kk, acc)))
  lg(V.JPair{kk, vv, rr}, V.WObj{}, acc)

def lexp_pair(rr, kk, vv, acc, ih_v, ih_r):
  match rr:
    case V.JNil{}:
      lexp_pair.last(kk, vv, acc, ih_v)
    case V.JNull{}:
      lexp_pair.go(V.JPair{kk, vv, V.JNull{}}, V.JNull{}, kk, vv, acc, {==}, {==}, ih_v, ih_r)
    case V.JBool{+t1}:
      lexp_pair.go(V.JPair{kk, vv, V.JBool{t1}}, V.JBool{t1}, kk, vv, acc, {==}, {==}, ih_v, ih_r)
    case V.JNum{+t1}:
      lexp_pair.go(V.JPair{kk, vv, V.JNum{t1}}, V.JNum{t1}, kk, vv, acc, {==}, {==}, ih_v, ih_r)
    case V.JStr{+t1}:
      lexp_pair.go(V.JPair{kk, vv, V.JStr{t1}}, V.JStr{t1}, kk, vv, acc, {==}, {==}, ih_v, ih_r)
    case V.JArr{+t1}:
      lexp_pair.go(V.JPair{kk, vv, V.JArr{t1}}, V.JArr{t1}, kk, vv, acc, {==}, {==}, ih_v, ih_r)
    case V.JObj{+t1}:
      lexp_pair.go(V.JPair{kk, vv, V.JObj{t1}}, V.JObj{t1}, kk, vv, acc, {==}, {==}, ih_v, ih_r)
    case V.JCons{+t1, +t2}:
      lexp_pair.go(V.JPair{kk, vv, V.JCons{t1, t2}}, V.JCons{t1, t2}, kk, vv, acc, {==}, {==}, ih_v, ih_r)
    case V.JPair{+t1, +t2, +t3}:
      lexp_pair.go(V.JPair{kk, vv, V.JPair{t1, t2, t3}}, V.JPair{t1, t2, t3}, kk, vv, acc, {==}, {==}, ih_v, ih_r)
    case V.JSpan{+t1, +t2}:
      lexp_pair.go(V.JPair{kk, vv, V.JSpan{t1, t2}}, V.JSpan{t1, t2}, kk, vv, acc, {==}, {==}, ih_v, ih_r)
    case V.JBind{+t1, +t2, +t3, +t4}:
      lexp_pair.go(V.JPair{kk, vv, V.JBind{t1, t2, t3, t4}}, V.JBind{t1, t2, t3, t4}, kk, vv, acc, {==}, {==}, ih_v,
        ih_r)

# the key an object cell names by its place in the source text
def skey(src: String, +nn: U32) -> String:
  V.span.str(src, nn, U32.is_zero(nn))

# lexp for an object cell whose key is a span, by what follows it
law lexp_bind:
  for rr: V.Json
  for +src: String
  for +nn: U32
  for +vv: V.Json
  for +acc: List<&2, Lex.Tok>
  for ih_v: lg(vv, V.WVal{}, keyed(skey(src, nn), acc))
  for ih_r: lg(rr, V.WObj{}, comma(vv, keyed(skey(src, nn), acc)))
  lg(V.JBind{src, nn, vv, rr}, V.WObj{}, acc)

def lexp_bind(rr, src, nn, vv, acc, ih_v, ih_r):
  match rr:
    case V.JNil{}:
      lexp_pair.last(skey(src, nn), vv, acc, ih_v)
    case V.JNull{}:
      lexp_pair.go(V.JBind{src, nn, vv, V.JNull{}}, V.JNull{}, skey(src, nn), vv, acc, {==}, {==}, ih_v, ih_r)
    case V.JBool{+t1}:
      lexp_pair.go(V.JBind{src, nn, vv, V.JBool{t1}}, V.JBool{t1}, skey(src, nn), vv, acc, {==}, {==}, ih_v, ih_r)
    case V.JNum{+t1}:
      lexp_pair.go(V.JBind{src, nn, vv, V.JNum{t1}}, V.JNum{t1}, skey(src, nn), vv, acc, {==}, {==}, ih_v, ih_r)
    case V.JStr{+t1}:
      lexp_pair.go(V.JBind{src, nn, vv, V.JStr{t1}}, V.JStr{t1}, skey(src, nn), vv, acc, {==}, {==}, ih_v, ih_r)
    case V.JArr{+t1}:
      lexp_pair.go(V.JBind{src, nn, vv, V.JArr{t1}}, V.JArr{t1}, skey(src, nn), vv, acc, {==}, {==}, ih_v, ih_r)
    case V.JObj{+t1}:
      lexp_pair.go(V.JBind{src, nn, vv, V.JObj{t1}}, V.JObj{t1}, skey(src, nn), vv, acc, {==}, {==}, ih_v, ih_r)
    case V.JCons{+t1, +t2}:
      lexp_pair.go(V.JBind{src, nn, vv, V.JCons{t1, t2}}, V.JCons{t1, t2}, skey(src, nn), vv, acc, {==}, {==}, ih_v,
        ih_r)
    case V.JPair{+t1, +t2, +t3}:
      lexp_pair.go(V.JBind{src, nn, vv, V.JPair{t1, t2, t3}}, V.JPair{t1, t2, t3}, skey(src, nn), vv, acc, {==}, {==},
        ih_v, ih_r)
    case V.JSpan{+t1, +t2}:
      lexp_pair.go(V.JBind{src, nn, vv, V.JSpan{t1, t2}}, V.JSpan{t1, t2}, skey(src, nn), vv, acc, {==}, {==}, ih_v,
        ih_r)
    case V.JBind{+t1, +t2, +t3, +t4}:
      lexp_pair.go(V.JBind{src, nn, vv, V.JBind{t1, t2, t3, t4}}, V.JBind{t1, t2, t3, t4}, skey(src, nn), vv, acc,
        {==}, {==}, ih_v, ih_r)

# the character lexer on a well-formed value's text
law lexp:
  for +val: V.Json
  for +sh: V.Shape
  for +h: {V.wf.go(val, sh) == True{} : Bool}
  for +acc: List<&2, Lex.Tok>
  lg(val, sh, acc)

def lexp(val, sh, h, acc):
  match val:
    case V.JNull{}:
      match sh:
        case V.WVal{}:
          lexp_word(V.JNull{}, "null", {==}, {==}, acc, {==})
        case V.WArr{}:
          M3.no(lg(V.JNull{}, V.WArr{}, acc), h)
        case V.WObj{}:
          M3.no(lg(V.JNull{}, V.WObj{}, acc), h)
    case V.JBool{bb}:
      match sh:
        case V.WVal{}:
          lexp_bool(bb, acc)
        case V.WArr{}:
          M3.no(lg(V.JBool{bb}, V.WArr{}, acc), h)
        case V.WObj{}:
          M3.no(lg(V.JBool{bb}, V.WObj{}, acc), h)
    case V.JNum{+raw}:
      match sh:
        case V.WVal{}:
          M2.lex_numl(String.to_list(raw), Equal.trans(Bool, D1.number(String.to_list(raw)), V.num.ok(raw), True{},
            Equal.sym(Bool, V.num.ok(raw), D1.number(String.to_list(raw)), L1.num_grammar(raw)), h), acc)
        case V.WArr{}:
          M3.no(lg(V.JNum{raw}, V.WArr{}, acc), h)
        case V.WObj{}:
          M3.no(lg(V.JNum{raw}, V.WObj{}, acc), h)
    case V.JStr{+txt}:
      match sh:
        case V.WVal{}:
          lex_quote(txt, acc)
        case V.WArr{}:
          M3.no(lg(V.JStr{txt}, V.WArr{}, acc), h)
        case V.WObj{}:
          M3.no(lg(V.JStr{txt}, V.WObj{}, acc), h)
    case V.JArr{+items}:
      match sh:
        case V.WVal{}:
          Equal.trans(Lex.Lex, Lex.run(String.to_list("[" ++ (Plain.print(items) ++ "]")), Lex.Lex{Lex.Idle{}, [],
            acc}), Lex.run(String.to_list(Plain.print(items) ++ "]"), Lex.Lex{Lex.Idle{}, [], Lex.TOpenArr{} <> acc}),
              Lex.Lex{Lex.Idle{}, [], List.reverse.go(&2, Lex.Tok, List.append(&2, Lex.Tok, M3.tj(items, V.WArr{}),
              [Lex.TCloseArr{}]), Lex.TOpenArr{} <> acc)}, M6.seq("[", Plain.print(items) ++ "]", Lex.Lex{Lex.Idle{},
                  [],
              acc}, Lex.Lex{Lex.Idle{}, [], Lex.TOpenArr{} <> acc}, {==}), Equal.trans(Lex.Lex,
              Lex.run(String.to_list(Plain.print(items) ++ "]"), Lex.Lex{Lex.Idle{}, [], Lex.TOpenArr{} <> acc}),
              Lex.run(String.to_list("]"), Lex.run(String.to_list(Plain.print(items)), Lex.Lex{Lex.Idle{}, [],
              Lex.TOpenArr{} <> acc})), Lex.Lex{Lex.Idle{}, [], List.reverse.go(&2, Lex.Tok, List.append(&2, Lex.Tok,
              M3.tj(items, V.WArr{}), [Lex.TCloseArr{}]), Lex.TOpenArr{} <> acc)}, M6.run_app(Plain.print(items), "]",
              Lex.Lex{Lex.Idle{}, [], Lex.TOpenArr{} <> acc}), Equal.trans(Lex.Lex, Lex.run(String.to_list("]"),
              Lex.run(String.to_list(Plain.print(items)), Lex.Lex{Lex.Idle{}, [], Lex.TOpenArr{} <> acc})),
              Lex.Lex{Lex.Idle{}, [], Lex.TCloseArr{} <> List.reverse.go(&2, Lex.Tok, M3.tj(items, V.WArr{}),
              Lex.TOpenArr{} <> acc)}, Lex.Lex{Lex.Idle{}, [], List.reverse.go(&2, Lex.Tok, List.append(&2, Lex.Tok,
              M3.tj(items, V.WArr{}), [Lex.TCloseArr{}]), Lex.TOpenArr{} <> acc)}, lexp(items, V.WArr{}, h,
              Lex.TOpenArr{} <> acc), Equal.sym(Lex.Lex, Lex.Lex{Lex.Idle{}, [], List.reverse.go(&2, Lex.Tok,
              List.append(&2, Lex.Tok, M3.tj(items, V.WArr{}), [Lex.TCloseArr{}]), Lex.TOpenArr{} <> acc)},
              Lex.Lex{Lex.Idle{}, [], Lex.TCloseArr{} <> List.reverse.go(&2, Lex.Tok, M3.tj(items, V.WArr{}),
              Lex.TOpenArr{} <> acc)}, Equal.cong(List<&2, Lex.Tok>, Lex.Lex, xx => Lex.Lex{Lex.Idle{}, [], xx},
              List.reverse.go(&2, Lex.Tok, List.append(&2, Lex.Tok, M3.tj(items, V.WArr{}), [Lex.TCloseArr{}]),
              Lex.TOpenArr{} <> acc), Lex.TCloseArr{} <> List.reverse.go(&2, Lex.Tok, M3.tj(items, V.WArr{}),
              Lex.TOpenArr{} <> acc), M7.rev_app(M3.tj(items, V.WArr{}), [Lex.TCloseArr{}], Lex.TOpenArr{} <> acc))))))
        case V.WArr{}:
          M3.no(lg(V.JArr{items}, V.WArr{}, acc), h)
        case V.WObj{}:
          M3.no(lg(V.JArr{items}, V.WObj{}, acc), h)
    case V.JObj{+pairs}:
      match sh:
        case V.WVal{}:
          Equal.trans(Lex.Lex, Lex.run(String.to_list("{" ++ (Plain.print(pairs) ++ "}")), Lex.Lex{Lex.Idle{}, [],
            acc}), Lex.run(String.to_list(Plain.print(pairs) ++ "}"), Lex.Lex{Lex.Idle{}, [], Lex.TOpenObj{} <> acc}),
              Lex.Lex{Lex.Idle{}, [], List.reverse.go(&2, Lex.Tok, List.append(&2, Lex.Tok, M3.tj(pairs, V.WObj{}),
              [Lex.TCloseObj{}]), Lex.TOpenObj{} <> acc)}, M6.seq("{", Plain.print(pairs) ++ "}", Lex.Lex{Lex.Idle{},
                  [],
              acc}, Lex.Lex{Lex.Idle{}, [], Lex.TOpenObj{} <> acc}, {==}), Equal.trans(Lex.Lex,
              Lex.run(String.to_list(Plain.print(pairs) ++ "}"), Lex.Lex{Lex.Idle{}, [], Lex.TOpenObj{} <> acc}),
              Lex.run(String.to_list("}"), Lex.run(String.to_list(Plain.print(pairs)), Lex.Lex{Lex.Idle{}, [],
              Lex.TOpenObj{} <> acc})), Lex.Lex{Lex.Idle{}, [], List.reverse.go(&2, Lex.Tok, List.append(&2, Lex.Tok,
              M3.tj(pairs, V.WObj{}), [Lex.TCloseObj{}]), Lex.TOpenObj{} <> acc)}, M6.run_app(Plain.print(pairs), "}",
              Lex.Lex{Lex.Idle{}, [], Lex.TOpenObj{} <> acc}), Equal.trans(Lex.Lex, Lex.run(String.to_list("}"),
              Lex.run(String.to_list(Plain.print(pairs)), Lex.Lex{Lex.Idle{}, [], Lex.TOpenObj{} <> acc})),
              Lex.Lex{Lex.Idle{}, [], Lex.TCloseObj{} <> List.reverse.go(&2, Lex.Tok, M3.tj(pairs, V.WObj{}),
              Lex.TOpenObj{} <> acc)}, Lex.Lex{Lex.Idle{}, [], List.reverse.go(&2, Lex.Tok, List.append(&2, Lex.Tok,
              M3.tj(pairs, V.WObj{}), [Lex.TCloseObj{}]), Lex.TOpenObj{} <> acc)}, lexp(pairs, V.WObj{}, h,
              Lex.TOpenObj{} <> acc), Equal.sym(Lex.Lex, Lex.Lex{Lex.Idle{}, [], List.reverse.go(&2, Lex.Tok,
              List.append(&2, Lex.Tok, M3.tj(pairs, V.WObj{}), [Lex.TCloseObj{}]), Lex.TOpenObj{} <> acc)},
              Lex.Lex{Lex.Idle{}, [], Lex.TCloseObj{} <> List.reverse.go(&2, Lex.Tok, M3.tj(pairs, V.WObj{}),
              Lex.TOpenObj{} <> acc)}, Equal.cong(List<&2, Lex.Tok>, Lex.Lex, xx => Lex.Lex{Lex.Idle{}, [], xx},
              List.reverse.go(&2, Lex.Tok, List.append(&2, Lex.Tok, M3.tj(pairs, V.WObj{}), [Lex.TCloseObj{}]),
              Lex.TOpenObj{} <> acc), Lex.TCloseObj{} <> List.reverse.go(&2, Lex.Tok, M3.tj(pairs, V.WObj{}),
              Lex.TOpenObj{} <> acc), M7.rev_app(M3.tj(pairs, V.WObj{}), [Lex.TCloseObj{}], Lex.TOpenObj{} <> acc))))))
        case V.WArr{}:
          M3.no(lg(V.JObj{pairs}, V.WArr{}, acc), h)
        case V.WObj{}:
          M3.no(lg(V.JObj{pairs}, V.WObj{}, acc), h)
    case V.JNil{}:
      match sh:
        case V.WVal{}:
          M3.no(lg(V.JNil{}, V.WVal{}, acc), h)
        case V.WArr{}:
          {==}
        case V.WObj{}:
          {==}
    case V.JCons{+hd, +tl}:
      match sh:
        case V.WVal{}:
          M3.no(lg(V.JCons{hd, tl}, V.WVal{}, acc), h)
        case V.WArr{}:
          lexp_cons(tl, hd, acc, lexp(hd, V.WVal{}, M3.stop_l(V.wf.go(hd, V.WVal{}), V.wf.go(tl, V.WArr{}), h), acc),
            lexp(tl, V.WArr{}, M3.stop_r(V.wf.go(hd, V.WVal{}), V.wf.go(tl, V.WArr{}), h), comma(hd, acc)))
        case V.WObj{}:
          M3.no(lg(V.JCons{hd, tl}, V.WObj{}, acc), h)
    case V.JPair{+kk, +vv, +rr}:
      match sh:
        case V.WVal{}:
          M3.no(lg(V.JPair{kk, vv, rr}, V.WVal{}, acc), h)
        case V.WArr{}:
          M3.no(lg(V.JPair{kk, vv, rr}, V.WArr{}, acc), h)
        case V.WObj{}:
          lexp_pair(rr, kk, vv, acc, lexp(vv, V.WVal{}, M3.stop_l(V.wf.go(vv, V.WVal{}), V.wf.go(rr, V.WObj{}), h),
            keyed(kk, acc)), lexp(rr, V.WObj{}, M3.stop_r(V.wf.go(vv, V.WVal{}), V.wf.go(rr, V.WObj{}), h),
            comma(vv, keyed(kk, acc))))
    case V.JSpan{+src, +nn}:
      match sh:
        case V.WVal{}:
          lex_quote(V.span.str(src, nn, U32.is_zero(nn)), acc)
        case V.WArr{}:
          M3.no(lg(V.JSpan{src, nn}, V.WArr{}, acc), h)
        case V.WObj{}:
          M3.no(lg(V.JSpan{src, nn}, V.WObj{}, acc), h)
    case V.JBind{+src, +nn, +vv, +rr}:
      match sh:
        case V.WVal{}:
          M3.no(lg(V.JBind{src, nn, vv, rr}, V.WVal{}, acc), h)
        case V.WArr{}:
          M3.no(lg(V.JBind{src, nn, vv, rr}, V.WArr{}, acc), h)
        case V.WObj{}:
          lexp_bind(rr, src, nn, vv, acc, lexp(vv, V.WVal{}, M3.stop_l(V.wf.go(vv, V.WVal{}), V.wf.go(rr, V.WObj{}), h),
            keyed(skey(src, nn), acc)), lexp(rr, V.WObj{}, M3.stop_r(V.wf.go(vv, V.WVal{}), V.wf.go(rr, V.WObj{}), h),
            comma(vv, keyed(skey(src, nn), acc))))
