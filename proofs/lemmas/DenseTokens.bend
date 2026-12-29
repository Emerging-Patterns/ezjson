# a value's tokens read out dense, and fixing their strings
import Base
import ../../src/value.bend as V
import ../../src/lex.bend as Lex
import ../../laws/defs/CursorAndNumberRules.bend as D1
import ./CharacterClasses.bend as M1
import ./LexemeOrder.bend as M2
import ./NumberCharsAreWordChars.bend as M3
import ./WellFormedCells.bend as M4
import ./WordLexing.bend as M5

# a JSON number's characters, from between tokens, make a word
law lex_numl:
  for +cs: List<&2, Char>
  for hn: {D1.number(cs) == True{} : Bool}
  for +toks: List<&2, Lex.Tok>
  {Lex.run(cs, Lex.Lex{Lex.Idle{}, [], toks}) == Lex.Lex{Lex.Word{}, List.reverse.go(&2, Char, cs, []), toks} : Lex.Lex}

def lex_numl(cs, hn, toks):
  match cs:
    case Nil{}:
      M2.no({Lex.run([], Lex.Lex{Lex.Idle{}, [], toks}) == Lex.Lex{Lex.Word{}, [], toks} : Lex.Lex}, hn)
    case Con{+hd, +tl}:
      M5.lex_word(hd, tl, M3.oth_number(hd <> tl, hn), toks)

# a literal name or a number, read from between tokens, is a word
def lex_lon(
  +w: String,
  +h: {D1.lit_or_num(w) == True{} : Bool},
  +toks: List<&2, Lex.Tok>
) -> {Lex.run(String.to_list(w), Lex.Lex{Lex.Idle{}, [], toks})
  == Lex.Lex{Lex.Word{}, List.reverse.go(&2, Char, String.to_list(w), []), toks} : Lex.Lex}:
  match w:
    case SNil{}:
      M2.no({Lex.run([], Lex.Lex{Lex.Idle{}, [], toks}) == Lex.Lex{Lex.Word{}, [], toks} : Lex.Lex}, h)
    case SCon{+hd, +tl}:
      M5.lex_word(hd, String.to_list(tl), M3.lon_oth(SCon{hd, tl}, h), toks)

# reversing twice gives back the list
law rev_rev:
  for +xs: List<&2, Lex.Tok>
  for +acc: List<&2, Lex.Tok>
  for +ys: List<&2, Lex.Tok>
  {List.reverse.go(&2, Lex.Tok, List.reverse.go(&2, Lex.Tok, xs, acc), ys) ==
    List.reverse.go(&2, Lex.Tok, acc, List.append(&2, Lex.Tok, xs, ys)) : List<&2, Lex.Tok>}

def rev_rev(xs, acc, ys):
  match xs:
    case Nil{}:
      {==}
    case Con{+hd, +tl}:
      rev_rev(tl, hd <> acc, ys)

# two appends of equal parts are equal
law app_cong:
  for aa: List<&2, Lex.Tok>
  for a2: List<&2, Lex.Tok>
  for bb: List<&2, Lex.Tok>
  for b2: List<&2, Lex.Tok>
  for ea: {aa == a2 : List<&2, Lex.Tok>}
  for eb: {bb == b2 : List<&2, Lex.Tok>}
  {List.append(&2, Lex.Tok, aa, bb) == List.append(&2, Lex.Tok, a2, b2) : List<&2, Lex.Tok>}

def app_cong(aa, _a2, bb, b2, ea, eb):
  %ea : {List.append(&2, Lex.Tok, aa, bb) == List.append(&2, Lex.Tok, _, b2) : List<&2, Lex.Tok>}
  %eb : {List.append(&2, Lex.Tok, aa, bb) == List.append(&2, Lex.Tok, aa, _) : List<&2, Lex.Tok>}
  {==}

# two token lists with a comma between
def comma(aa: List<&2, Lex.Tok>, bb: List<&2, Lex.Tok>) -> List<&2, Lex.Tok>:
  List.append(&2, Lex.Tok, aa, Lex.TComma{} <> bb)

# a member's tokens: its key, a colon and the rest
def member(kk: String, rest: List<&2, Lex.Tok>) -> List<&2, Lex.Tok>:
  Lex.TStr{kk} <> Lex.TColon{} <> rest

# the key of a member that names it by its place in the source text
def skey(src: String, +nn: U32) -> String:
  V.span.str(src, nn, U32.is_zero(nn))

# equal lists on both sides of a comma
def comma_cong(
  +aa: List<&2, Lex.Tok>,
  +a2: List<&2, Lex.Tok>,
  +bb: List<&2, Lex.Tok>,
  +b2: List<&2, Lex.Tok>,
  ea: {aa == a2 : List<&2, Lex.Tok>},
  eb: {bb == b2 : List<&2, Lex.Tok>}
) -> {comma(aa, bb) == comma(a2, b2) : List<&2, Lex.Tok>}:
  app_cong(aa, a2, Lex.TComma{} <> bb, Lex.TComma{} <> b2, ea,
    Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, yy => Lex.TComma{} <> yy, bb, b2, eb))

# appending nothing
law lapp_nil:
  for +xs: List<&2, Lex.Tok>
  {List.append(&2, Lex.Tok, xs, []) == xs : List<&2, Lex.Tok>}

def lapp_nil(xs):
  match xs:
    case Nil{}:
      {==}
    case Con{hd, +tl}:
      Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, yy => hd <> yy, List.append(&2, Lex.Tok, tl, []), tl,
        lapp_nil(tl))

# spans replaced in two token lists joined by a comma, each without spans
law dens_sep:
  for +aa: List<&2, Lex.Tok>
  for +bb: List<&2, Lex.Tok>
  for ea: {M2.dens(aa) == aa : List<&2, Lex.Tok>}
  for eb: {M2.dens(bb) == bb : List<&2, Lex.Tok>}
  {M2.dens(List.append(&2, Lex.Tok, aa, Lex.TComma{} <> bb)) == List.append(&2, Lex.Tok, aa,
    Lex.TComma{} <> bb) : List<&2, Lex.Tok>}

def dens_sep(aa, bb, ea, eb):
  Equal.trans(List<&2, Lex.Tok>, M2.dens(List.append(&2, Lex.Tok, aa, Lex.TComma{} <> bb)),
    List.append(&2, Lex.Tok, M2.dens(aa), Lex.TComma{} <> M2.dens(bb)), List.append(&2, Lex.Tok, aa,
        Lex.TComma{} <> bb),
    M1.dens_app(aa, Lex.TComma{} <> bb),
    app_cong(M2.dens(aa), aa, Lex.TComma{} <> M2.dens(bb), Lex.TComma{} <> bb, ea,
      Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, yy => Lex.TComma{} <> yy, M2.dens(bb), bb, eb)))

# a value with its strings fixed as print writes them, and its spans and
# bound keys as owned strings, by shape as tj reads it
def fxv(val: V.Json, sh: V.Shape) -> V.Json:
  match val sh:
    case V.JStr{txt} V.WVal{}:
      V.JStr{M2.fixs(String.to_list(txt))}
    case V.JSpan{src, +nn} V.WVal{}:
      V.JStr{M2.fixs(String.to_list(V.span.str(src, nn, U32.is_zero(nn))))}
    case V.JArr{items} V.WVal{}:
      V.JArr{fxv(items, V.WArr{})}
    case V.JObj{pairs} V.WVal{}:
      V.JObj{fxv(pairs, V.WObj{})}
    case V.JCons{hd, tl} V.WArr{}:
      V.JCons{fxv(hd, V.WVal{}), fxv(tl, V.WArr{})}
    case V.JPair{kk, vv, rr} V.WObj{}:
      V.JPair{M2.fixs(String.to_list(kk)), fxv(vv, V.WVal{}), fxv(rr, V.WObj{})}
    case V.JBind{src, +nn, vv, rr} V.WObj{}:
      V.JPair{M2.fixs(String.to_list(V.span.str(src, nn, U32.is_zero(nn)))), fxv(vv, V.WVal{}), fxv(rr, V.WObj{})}
    case other _:
      other

# a value's tokens once its strings and keys are fixed
def fixed(val: V.Json, +sh: V.Shape) -> List<&2, Lex.Tok>:
  M4.tj_r(fxv(val, sh), sh)

# that those are its tokens as they stand
def Same(+val: V.Json, +sh: V.Shape) -> Type:
  {M2.tj(val, sh) == fixed(val, sh) : List<&2, Lex.Tok>}

# a key as print writes it, fixed
def fkey(kk: String) -> String:
  M2.fixs(String.to_list(kk))

# tj_fx for an array cell before another: e1 and e2 say how the tokens of the
# cell, and of the cell fixed, are made
def tj_fx_cons.go(
  +tl: V.Json,
  +hd: V.Json,
  e1: {comma(M2.tj(hd, V.WVal{}), M2.tj(tl, V.WArr{})) == M2.tj(V.JCons{hd, tl}, V.WArr{}) : List<&2, Lex.Tok>},
  e2: {comma(fixed(hd, V.WVal{}), fixed(tl, V.WArr{})) == fixed(V.JCons{hd, tl}, V.WArr{}) : List<&2, Lex.Tok>},
  ih_hd: Same(hd, V.WVal{}),
  ih_tl: Same(tl, V.WArr{})
) -> Same(V.JCons{hd, tl}, V.WArr{}):
  %e1 : {_ == fixed(V.JCons{hd, tl}, V.WArr{}) : List<&2, Lex.Tok>}
  %e2 : {comma(M2.tj(hd, V.WVal{}), M2.tj(tl, V.WArr{})) == _ : List<&2, Lex.Tok>}
  comma_cong(M2.tj(hd, V.WVal{}), fixed(hd, V.WVal{}), M2.tj(tl, V.WArr{}),
    fixed(tl, V.WArr{}), ih_hd, ih_tl)

# tj_fx for an array cell, by what follows it
law tj_fx_cons:
  for tl: V.Json
  for +hd: V.Json
  for ih_hd: Same(hd, V.WVal{})
  for ih_tl: Same(tl, V.WArr{})
  Same(V.JCons{hd, tl}, V.WArr{})

def tj_fx_cons(tl, hd, ih_hd, ih_tl):
  match tl:
    case V.JNull{}:
      tj_fx_cons.go(V.JNull{}, hd, {==}, {==}, ih_hd, ih_tl)
    case V.JBool{+b1}:
      tj_fx_cons.go(V.JBool{b1}, hd, {==}, {==}, ih_hd, ih_tl)
    case V.JNum{+b1}:
      tj_fx_cons.go(V.JNum{b1}, hd, {==}, {==}, ih_hd, ih_tl)
    case V.JStr{+b1}:
      tj_fx_cons.go(V.JStr{b1}, hd, {==}, {==}, ih_hd, ih_tl)
    case V.JArr{+b1}:
      tj_fx_cons.go(V.JArr{b1}, hd, {==}, {==}, ih_hd, ih_tl)
    case V.JObj{+b1}:
      tj_fx_cons.go(V.JObj{b1}, hd, {==}, {==}, ih_hd, ih_tl)
    case V.JNil{}:
      ih_hd
    case V.JCons{+b1, +b2}:
      tj_fx_cons.go(V.JCons{b1, b2}, hd, {==}, {==}, ih_hd, ih_tl)
    case V.JPair{+b1, +b2, +b3}:
      tj_fx_cons.go(V.JPair{b1, b2, b3}, hd, {==}, {==}, ih_hd, ih_tl)
    case V.JSpan{+b1, +b2}:
      tj_fx_cons.go(V.JSpan{b1, b2}, hd, {==}, {==}, ih_hd, ih_tl)
    case V.JBind{+b1, +b2, +b3, +b4}:
      tj_fx_cons.go(V.JBind{b1, b2, b3, b4}, hd, {==}, {==}, ih_hd, ih_tl)

# tj_fx for a member before another, however the cell keeps its key
def tj_fx_pair.go(
  +cell: V.Json,
  +rr: V.Json,
  +kk: String,
  +vv: V.Json,
  e1: {member(fkey(kk), comma(M2.tj(vv, V.WVal{}), M2.tj(rr, V.WObj{}))) == M2.tj(cell, V.WObj{}) : List<&2, Lex.Tok>},
  e2: {member(fkey(kk), comma(fixed(vv, V.WVal{}), fixed(rr, V.WObj{}))) == fixed(cell, V.WObj{}) : List<&2, Lex.Tok>},
  ih_v: Same(vv, V.WVal{}),
  ih_r: Same(rr, V.WObj{})
) -> Same(cell, V.WObj{}):
  +fk = {fkey(kk) : String}
  +aa = {comma(M2.tj(vv, V.WVal{}), M2.tj(rr, V.WObj{})) : List<&2, Lex.Tok>}
  +bb = {comma(fixed(vv, V.WVal{}), fixed(rr, V.WObj{})) : List<&2, Lex.Tok>}
  %e1 : {_ == fixed(cell, V.WObj{}) : List<&2, Lex.Tok>}
  %e2 : {member(fk, aa) == _ : List<&2, Lex.Tok>}
  Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, zz => member(fk, zz), aa, bb,
    comma_cong(M2.tj(vv, V.WVal{}), fixed(vv, V.WVal{}), M2.tj(rr, V.WObj{}),
      fixed(rr, V.WObj{}), ih_v, ih_r))

# tj_fx for the last member
def tj_fx_pair.last(
  +kk: String,
  +vv: V.Json,
  ih_v: Same(vv, V.WVal{})
) -> {member(kk, M2.tj(vv, V.WVal{})) == member(kk, fixed(vv, V.WVal{})) : List<&2, Lex.Tok>}:
  Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, zz => member(kk, zz), M2.tj(vv, V.WVal{}),
    fixed(vv, V.WVal{}), ih_v)

# tj_fx for an object cell, by what follows it
law tj_fx_pair:
  for rr: V.Json
  for +kk: String
  for +vv: V.Json
  for ih_v: Same(vv, V.WVal{})
  for ih_r: Same(rr, V.WObj{})
  Same(V.JPair{kk, vv, rr}, V.WObj{})

def tj_fx_pair(rr, kk, vv, ih_v, ih_r):
  match rr:
    case V.JNull{}:
      tj_fx_pair.go(V.JPair{kk, vv, V.JNull{}}, V.JNull{}, kk, vv, {==}, {==}, ih_v, ih_r)
    case V.JBool{+b1}:
      tj_fx_pair.go(V.JPair{kk, vv, V.JBool{b1}}, V.JBool{b1}, kk, vv, {==}, {==}, ih_v, ih_r)
    case V.JNum{+b1}:
      tj_fx_pair.go(V.JPair{kk, vv, V.JNum{b1}}, V.JNum{b1}, kk, vv, {==}, {==}, ih_v, ih_r)
    case V.JStr{+b1}:
      tj_fx_pair.go(V.JPair{kk, vv, V.JStr{b1}}, V.JStr{b1}, kk, vv, {==}, {==}, ih_v, ih_r)
    case V.JArr{+b1}:
      tj_fx_pair.go(V.JPair{kk, vv, V.JArr{b1}}, V.JArr{b1}, kk, vv, {==}, {==}, ih_v, ih_r)
    case V.JObj{+b1}:
      tj_fx_pair.go(V.JPair{kk, vv, V.JObj{b1}}, V.JObj{b1}, kk, vv, {==}, {==}, ih_v, ih_r)
    case V.JNil{}:
      tj_fx_pair.last(fkey(kk), vv, ih_v)
    case V.JCons{+b1, +b2}:
      tj_fx_pair.go(V.JPair{kk, vv, V.JCons{b1, b2}}, V.JCons{b1, b2}, kk, vv, {==}, {==}, ih_v, ih_r)
    case V.JPair{+b1, +b2, +b3}:
      tj_fx_pair.go(V.JPair{kk, vv, V.JPair{b1, b2, b3}}, V.JPair{b1, b2, b3}, kk, vv, {==}, {==}, ih_v, ih_r)
    case V.JSpan{+b1, +b2}:
      tj_fx_pair.go(V.JPair{kk, vv, V.JSpan{b1, b2}}, V.JSpan{b1, b2}, kk, vv, {==}, {==}, ih_v, ih_r)
    case V.JBind{+b1, +b2, +b3, +b4}:
      tj_fx_pair.go(V.JPair{kk, vv, V.JBind{b1, b2, b3, b4}}, V.JBind{b1, b2, b3, b4}, kk, vv, {==}, {==}, ih_v, ih_r)

# tj_fx for an object cell whose key is a span, by what follows it
law tj_fx_bind:
  for rr: V.Json
  for +src: String
  for +nn: U32
  for +vv: V.Json
  for ih_v: Same(vv, V.WVal{})
  for ih_r: Same(rr, V.WObj{})
  Same(V.JBind{src, nn, vv, rr}, V.WObj{})

def tj_fx_bind(rr, src, nn, vv, ih_v, ih_r):
  match rr:
    case V.JNull{}:
      tj_fx_pair.go(V.JBind{src, nn, vv, V.JNull{}}, V.JNull{},
        skey(src, nn), vv, {==}, {==}, ih_v, ih_r)
    case V.JBool{+b1}:
      tj_fx_pair.go(V.JBind{src, nn, vv, V.JBool{b1}}, V.JBool{b1},
        skey(src, nn), vv, {==}, {==}, ih_v, ih_r)
    case V.JNum{+b1}:
      tj_fx_pair.go(V.JBind{src, nn, vv, V.JNum{b1}}, V.JNum{b1},
        skey(src, nn), vv, {==}, {==}, ih_v, ih_r)
    case V.JStr{+b1}:
      tj_fx_pair.go(V.JBind{src, nn, vv, V.JStr{b1}}, V.JStr{b1},
        skey(src, nn), vv, {==}, {==}, ih_v, ih_r)
    case V.JArr{+b1}:
      tj_fx_pair.go(V.JBind{src, nn, vv, V.JArr{b1}}, V.JArr{b1},
        skey(src, nn), vv, {==}, {==}, ih_v, ih_r)
    case V.JObj{+b1}:
      tj_fx_pair.go(V.JBind{src, nn, vv, V.JObj{b1}}, V.JObj{b1},
        skey(src, nn), vv, {==}, {==}, ih_v, ih_r)
    case V.JNil{}:
      tj_fx_pair.last(fkey(skey(src, nn)), vv, ih_v)
    case V.JCons{+b1, +b2}:
      tj_fx_pair.go(V.JBind{src, nn, vv, V.JCons{b1, b2}}, V.JCons{b1, b2},
        skey(src, nn), vv, {==}, {==}, ih_v, ih_r)
    case V.JPair{+b1, +b2, +b3}:
      tj_fx_pair.go(V.JBind{src, nn, vv, V.JPair{b1, b2, b3}}, V.JPair{b1, b2, b3},
        skey(src, nn), vv, {==}, {==}, ih_v, ih_r)
    case V.JSpan{+b1, +b2}:
      tj_fx_pair.go(V.JBind{src, nn, vv, V.JSpan{b1, b2}}, V.JSpan{b1, b2},
        skey(src, nn), vv, {==}, {==}, ih_v, ih_r)
    case V.JBind{+b1, +b2, +b3, +b4}:
      tj_fx_pair.go(V.JBind{src, nn, vv, V.JBind{b1, b2, b3, b4}}, V.JBind{b1, b2, b3, b4},
        skey(src, nn), vv, {==}, {==}, ih_v, ih_r)

# whether a shape is not the array cells'
def off_arr(sh: V.Shape) -> Bool:
  match sh:
    case V.WArr{}:
      False{}
    case _:
      True{}

# whether a shape is not the object cells'
def off_obj(sh: V.Shape) -> Bool:
  match sh:
    case V.WObj{}:
      False{}
    case _:
      True{}

# tj_fx for an array cell where its shape is not the one it has
law tj_fx_cx:
  for sh: V.Shape
  for tl: V.Json
  for +hd: V.Json
  for h: {off_arr(sh) == True{} : Bool}
  Same(V.JCons{hd, tl}, sh)

def tj_fx_cx(sh, tl, hd, h):
  match sh:
    case V.WVal{}:
      match tl:
        case V.JNull{}:
          {==}
        case V.JBool{+b1}:
          {==}
        case V.JNum{+b1}:
          {==}
        case V.JStr{+b1}:
          {==}
        case V.JArr{+b1}:
          {==}
        case V.JObj{+b1}:
          {==}
        case V.JNil{}:
          {==}
        case V.JCons{+b1, +b2}:
          {==}
        case V.JPair{+b1, +b2, +b3}:
          {==}
        case V.JSpan{+b1, +b2}:
          {==}
        case V.JBind{+b1, +b2, +b3, +b4}:
          {==}
    case V.WArr{}:
      M2.no(Same(V.JCons{hd, tl}, V.WArr{}), h)
    case V.WObj{}:
      match tl:
        case V.JNull{}:
          {==}
        case V.JBool{+b1}:
          {==}
        case V.JNum{+b1}:
          {==}
        case V.JStr{+b1}:
          {==}
        case V.JArr{+b1}:
          {==}
        case V.JObj{+b1}:
          {==}
        case V.JNil{}:
          {==}
        case V.JCons{+b1, +b2}:
          {==}
        case V.JPair{+b1, +b2, +b3}:
          {==}
        case V.JSpan{+b1, +b2}:
          {==}
        case V.JBind{+b1, +b2, +b3, +b4}:
          {==}

# tj_fx for an object cell where its shape is not the one it has
law tj_fx_px:
  for sh: V.Shape
  for tl: V.Json
  for +kk: String
  for +vv: V.Json
  for h: {off_obj(sh) == True{} : Bool}
  Same(V.JPair{kk, vv, tl}, sh)

def tj_fx_px(sh, tl, kk, vv, h):
  match sh:
    case V.WVal{}:
      match tl:
        case V.JNull{}:
          {==}
        case V.JBool{+b1}:
          {==}
        case V.JNum{+b1}:
          {==}
        case V.JStr{+b1}:
          {==}
        case V.JArr{+b1}:
          {==}
        case V.JObj{+b1}:
          {==}
        case V.JNil{}:
          {==}
        case V.JCons{+b1, +b2}:
          {==}
        case V.JPair{+b1, +b2, +b3}:
          {==}
        case V.JSpan{+b1, +b2}:
          {==}
        case V.JBind{+b1, +b2, +b3, +b4}:
          {==}
    case V.WArr{}:
      match tl:
        case V.JNull{}:
          {==}
        case V.JBool{+b1}:
          {==}
        case V.JNum{+b1}:
          {==}
        case V.JStr{+b1}:
          {==}
        case V.JArr{+b1}:
          {==}
        case V.JObj{+b1}:
          {==}
        case V.JNil{}:
          {==}
        case V.JCons{+b1, +b2}:
          {==}
        case V.JPair{+b1, +b2, +b3}:
          {==}
        case V.JSpan{+b1, +b2}:
          {==}
        case V.JBind{+b1, +b2, +b3, +b4}:
          {==}
    case V.WObj{}:
      M2.no(Same(V.JPair{kk, vv, tl}, V.WObj{}), h)

# tj_fx for an object cell whose key is a span where its shape is not the one it has
law tj_fx_bx:
  for sh: V.Shape
  for tl: V.Json
  for +src: String
  for +nn: U32
  for +vv: V.Json
  for h: {off_obj(sh) == True{} : Bool}
  Same(V.JBind{src, nn, vv, tl}, sh)

def tj_fx_bx(sh, tl, src, nn, vv, h):
  match sh:
    case V.WVal{}:
      match tl:
        case V.JNull{}:
          {==}
        case V.JBool{+b1}:
          {==}
        case V.JNum{+b1}:
          {==}
        case V.JStr{+b1}:
          {==}
        case V.JArr{+b1}:
          {==}
        case V.JObj{+b1}:
          {==}
        case V.JNil{}:
          {==}
        case V.JCons{+b1, +b2}:
          {==}
        case V.JPair{+b1, +b2, +b3}:
          {==}
        case V.JSpan{+b1, +b2}:
          {==}
        case V.JBind{+b1, +b2, +b3, +b4}:
          {==}
    case V.WArr{}:
      match tl:
        case V.JNull{}:
          {==}
        case V.JBool{+b1}:
          {==}
        case V.JNum{+b1}:
          {==}
        case V.JStr{+b1}:
          {==}
        case V.JArr{+b1}:
          {==}
        case V.JObj{+b1}:
          {==}
        case V.JNil{}:
          {==}
        case V.JCons{+b1, +b2}:
          {==}
        case V.JPair{+b1, +b2, +b3}:
          {==}
        case V.JSpan{+b1, +b2}:
          {==}
        case V.JBind{+b1, +b2, +b3, +b4}:
          {==}
    case V.WObj{}:
      M2.no(Same(V.JBind{src, nn, vv, tl}, V.WObj{}), h)

# a value's tokens are those of its strings fixed
law tj_fx:
  for +val: V.Json
  for +sh: V.Shape
  {M2.tj(val, sh) == M4.tj_r(fxv(val, sh), sh) : List<&2, Lex.Tok>}

def tj_fx(val, sh):
  match val:
    case V.JNull{}:
      match sh:
        case V.WVal{}:
          {==}
        case V.WArr{}:
          {==}
        case V.WObj{}:
          {==}
    case V.JBool{True{}}:
      match sh:
        case V.WVal{}:
          {==}
        case V.WArr{}:
          {==}
        case V.WObj{}:
          {==}
    case V.JBool{False{}}:
      match sh:
        case V.WVal{}:
          {==}
        case V.WArr{}:
          {==}
        case V.WObj{}:
          {==}
    case V.JNum{+a1}:
      match sh:
        case V.WVal{}:
          {==}
        case V.WArr{}:
          {==}
        case V.WObj{}:
          {==}
    case V.JStr{+a1}:
      match sh:
        case V.WVal{}:
          {==}
        case V.WArr{}:
          {==}
        case V.WObj{}:
          {==}
    case V.JArr{+a1}:
      match sh:
        case V.WVal{}:
          Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, zz => Lex.TOpenArr{} <> List.append(&2, Lex.Tok, zz,
            [Lex.TCloseArr{}]), M2.tj(a1, V.WArr{}), fixed(a1, V.WArr{}), tj_fx(a1, V.WArr{}))
        case V.WArr{}:
          {==}
        case V.WObj{}:
          {==}
    case V.JObj{+a1}:
      match sh:
        case V.WVal{}:
          Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, zz => Lex.TOpenObj{} <> List.append(&2, Lex.Tok, zz,
            [Lex.TCloseObj{}]), M2.tj(a1, V.WObj{}), fixed(a1, V.WObj{}), tj_fx(a1, V.WObj{}))
        case V.WArr{}:
          {==}
        case V.WObj{}:
          {==}
    case V.JNil{}:
      match sh:
        case V.WVal{}:
          {==}
        case V.WArr{}:
          {==}
        case V.WObj{}:
          {==}
    case V.JCons{+a1, +a2}:
      match sh:
        case V.WVal{}:
          tj_fx_cx(V.WVal{}, a2, a1, {==})
        case V.WArr{}:
          tj_fx_cons(a2, a1, tj_fx(a1, V.WVal{}), tj_fx(a2, V.WArr{}))
        case V.WObj{}:
          tj_fx_cx(V.WObj{}, a2, a1, {==})
    case V.JPair{+a1, +a2, +a3}:
      match sh:
        case V.WVal{}:
          tj_fx_px(V.WVal{}, a3, a1, a2, {==})
        case V.WArr{}:
          tj_fx_px(V.WArr{}, a3, a1, a2, {==})
        case V.WObj{}:
          tj_fx_pair(a3, a1, a2, tj_fx(a2, V.WVal{}), tj_fx(a3, V.WObj{}))
    case V.JSpan{+a1, +a2}:
      match sh:
        case V.WVal{}:
          {==}
        case V.WArr{}:
          {==}
        case V.WObj{}:
          {==}
    case V.JBind{+a1, +a2, +a3, +a4}:
      match sh:
        case V.WVal{}:
          tj_fx_bx(V.WVal{}, a4, a1, a2, a3, {==})
        case V.WArr{}:
          tj_fx_bx(V.WArr{}, a4, a1, a2, a3, {==})
        case V.WObj{}:
          tj_fx_bind(a4, a1, a2, a3, tj_fx(a3, V.WVal{}), tj_fx(a4, V.WObj{}))

# dens_tj for a boolean
law dens_bool_r:
  for bb: Bool
  for sh: V.Shape
  {M2.dens(M4.tj_r(V.JBool{bb}, sh)) == M4.tj_r(V.JBool{bb}, sh) : List<&2, Lex.Tok>}

def dens_bool_r(bb, sh):
  match bb:
    case True{}:
      match sh:
        case V.WVal{}:
          {==}
        case V.WArr{}:
          {==}
        case V.WObj{}:
          {==}
    case False{}:
      match sh:
        case V.WVal{}:
          {==}
        case V.WArr{}:
          {==}
        case V.WObj{}:
          {==}

# dens_tj for an array cell, by what follows it
law dens_cons_r:
  for tl: V.Json
  for sh: V.Shape
  for +hd: V.Json
  for ih_hd: {M2.dens(M4.tj_r(hd, V.WVal{})) == M4.tj_r(hd, V.WVal{}) : List<&2, Lex.Tok>}
  for ih_tl: {M2.dens(M4.tj_r(tl, V.WArr{})) == M4.tj_r(tl, V.WArr{}) : List<&2, Lex.Tok>}
  {M2.dens(M4.tj_r(V.JCons{hd, tl}, sh)) == M4.tj_r(V.JCons{hd, tl}, sh) : List<&2, Lex.Tok>}

def dens_cons_r(tl, sh, hd, ih_hd, ih_tl):
  match tl sh:
    case V.JNull{} V.WVal{}:
      {==}
    case V.JNull{} V.WArr{}:
      dens_sep(M4.tj_r(hd, V.WVal{}), M4.tj_r(V.JNull{}, V.WArr{}), ih_hd, ih_tl)
    case V.JNull{} V.WObj{}:
      {==}
    case V.JBool{+b1} V.WVal{}:
      {==}
    case V.JBool{+b1} V.WArr{}:
      dens_sep(M4.tj_r(hd, V.WVal{}), M4.tj_r(V.JBool{b1}, V.WArr{}), ih_hd, ih_tl)
    case V.JBool{+b1} V.WObj{}:
      {==}
    case V.JNum{+b1} V.WVal{}:
      {==}
    case V.JNum{+b1} V.WArr{}:
      dens_sep(M4.tj_r(hd, V.WVal{}), M4.tj_r(V.JNum{b1}, V.WArr{}), ih_hd, ih_tl)
    case V.JNum{+b1} V.WObj{}:
      {==}
    case V.JStr{+b1} V.WVal{}:
      {==}
    case V.JStr{+b1} V.WArr{}:
      dens_sep(M4.tj_r(hd, V.WVal{}), M4.tj_r(V.JStr{b1}, V.WArr{}), ih_hd, ih_tl)
    case V.JStr{+b1} V.WObj{}:
      {==}
    case V.JArr{+b1} V.WVal{}:
      {==}
    case V.JArr{+b1} V.WArr{}:
      dens_sep(M4.tj_r(hd, V.WVal{}), M4.tj_r(V.JArr{b1}, V.WArr{}), ih_hd, ih_tl)
    case V.JArr{+b1} V.WObj{}:
      {==}
    case V.JObj{+b1} V.WVal{}:
      {==}
    case V.JObj{+b1} V.WArr{}:
      dens_sep(M4.tj_r(hd, V.WVal{}), M4.tj_r(V.JObj{b1}, V.WArr{}), ih_hd, ih_tl)
    case V.JObj{+b1} V.WObj{}:
      {==}
    case V.JNil{} V.WVal{}:
      {==}
    case V.JNil{} V.WArr{}:
      ih_hd
    case V.JNil{} V.WObj{}:
      {==}
    case V.JCons{+b1, +b2} V.WVal{}:
      {==}
    case V.JCons{+b1, +b2} V.WArr{}:
      dens_sep(M4.tj_r(hd, V.WVal{}), M4.tj_r(V.JCons{b1, b2}, V.WArr{}), ih_hd, ih_tl)
    case V.JCons{+b1, +b2} V.WObj{}:
      {==}
    case V.JPair{+b1, +b2, +b3} V.WVal{}:
      {==}
    case V.JPair{+b1, +b2, +b3} V.WArr{}:
      dens_sep(M4.tj_r(hd, V.WVal{}), M4.tj_r(V.JPair{b1, b2, b3}, V.WArr{}), ih_hd, ih_tl)
    case V.JPair{+b1, +b2, +b3} V.WObj{}:
      {==}
    case V.JSpan{+b1, +b2} V.WVal{}:
      {==}
    case V.JSpan{+b1, +b2} V.WArr{}:
      dens_sep(M4.tj_r(hd, V.WVal{}), M4.tj_r(V.JSpan{b1, b2}, V.WArr{}), ih_hd, ih_tl)
    case V.JSpan{+b1, +b2} V.WObj{}:
      {==}
    case V.JBind{+b1, +b2, +b3, +b4} V.WVal{}:
      {==}
    case V.JBind{+b1, +b2, +b3, +b4} V.WArr{}:
      dens_sep(M4.tj_r(hd, V.WVal{}), M4.tj_r(V.JBind{b1, b2, b3, b4}, V.WArr{}), ih_hd, ih_tl)
    case V.JBind{+b1, +b2, +b3, +b4} V.WObj{}:
      {==}

# spans replaced in a member's tokens, where the tokens after the key have none
def dens_key(
  +kk: String,
  +aa: List<&2, Lex.Tok>,
  ea: {M2.dens(aa) == aa : List<&2, Lex.Tok>}
) -> {M2.dens(member(kk, aa)) == member(kk, aa) : List<&2, Lex.Tok>}:
  Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, yy => member(kk, yy), M2.dens(aa), aa, ea)

# and where a comma and the next cell's tokens follow
def dens_more(
  +kk: String,
  +aa: List<&2, Lex.Tok>,
  +bb: List<&2, Lex.Tok>,
  ea: {M2.dens(aa) == aa : List<&2, Lex.Tok>},
  eb: {M2.dens(bb) == bb : List<&2, Lex.Tok>}
) -> {M2.dens(member(kk, comma(aa, bb))) == member(kk, comma(aa, bb)) : List<&2, Lex.Tok>}:
  dens_key(kk, comma(aa, bb), dens_sep(aa, bb, ea, eb))

# dens_tj for an object cell, by what follows it
law dens_pair_r:
  for rr: V.Json
  for sh: V.Shape
  for +kk: String
  for +vv: V.Json
  for ih_v: {M2.dens(M4.tj_r(vv, V.WVal{})) == M4.tj_r(vv, V.WVal{}) : List<&2, Lex.Tok>}
  for ih_r: {M2.dens(M4.tj_r(rr, V.WObj{})) == M4.tj_r(rr, V.WObj{}) : List<&2, Lex.Tok>}
  {M2.dens(M4.tj_r(V.JPair{kk, vv, rr}, sh)) == M4.tj_r(V.JPair{kk, vv, rr}, sh) : List<&2, Lex.Tok>}

def dens_pair_r(rr, sh, kk, vv, ih_v, ih_r):
  match rr sh:
    case V.JNull{} V.WVal{}:
      {==}
    case V.JNull{} V.WArr{}:
      {==}
    case V.JNull{} V.WObj{}:
      dens_more(kk, M4.tj_r(vv, V.WVal{}), M4.tj_r(V.JNull{}, V.WObj{}), ih_v, ih_r)
    case V.JBool{+b1} V.WVal{}:
      {==}
    case V.JBool{+b1} V.WArr{}:
      {==}
    case V.JBool{+b1} V.WObj{}:
      dens_more(kk, M4.tj_r(vv, V.WVal{}), M4.tj_r(V.JBool{b1}, V.WObj{}), ih_v, ih_r)
    case V.JNum{+b1} V.WVal{}:
      {==}
    case V.JNum{+b1} V.WArr{}:
      {==}
    case V.JNum{+b1} V.WObj{}:
      dens_more(kk, M4.tj_r(vv, V.WVal{}), M4.tj_r(V.JNum{b1}, V.WObj{}), ih_v, ih_r)
    case V.JStr{+b1} V.WVal{}:
      {==}
    case V.JStr{+b1} V.WArr{}:
      {==}
    case V.JStr{+b1} V.WObj{}:
      dens_more(kk, M4.tj_r(vv, V.WVal{}), M4.tj_r(V.JStr{b1}, V.WObj{}), ih_v, ih_r)
    case V.JArr{+b1} V.WVal{}:
      {==}
    case V.JArr{+b1} V.WArr{}:
      {==}
    case V.JArr{+b1} V.WObj{}:
      dens_more(kk, M4.tj_r(vv, V.WVal{}), M4.tj_r(V.JArr{b1}, V.WObj{}), ih_v, ih_r)
    case V.JObj{+b1} V.WVal{}:
      {==}
    case V.JObj{+b1} V.WArr{}:
      {==}
    case V.JObj{+b1} V.WObj{}:
      dens_more(kk, M4.tj_r(vv, V.WVal{}), M4.tj_r(V.JObj{b1}, V.WObj{}), ih_v, ih_r)
    case V.JNil{} V.WVal{}:
      {==}
    case V.JNil{} V.WArr{}:
      {==}
    case V.JNil{} V.WObj{}:
      dens_key(kk, M4.tj_r(vv, V.WVal{}), ih_v)
    case V.JCons{+b1, +b2} V.WVal{}:
      {==}
    case V.JCons{+b1, +b2} V.WArr{}:
      {==}
    case V.JCons{+b1, +b2} V.WObj{}:
      dens_more(kk, M4.tj_r(vv, V.WVal{}), M4.tj_r(V.JCons{b1, b2}, V.WObj{}), ih_v, ih_r)
    case V.JPair{+b1, +b2, +b3} V.WVal{}:
      {==}
    case V.JPair{+b1, +b2, +b3} V.WArr{}:
      {==}
    case V.JPair{+b1, +b2, +b3} V.WObj{}:
      dens_more(kk, M4.tj_r(vv, V.WVal{}), M4.tj_r(V.JPair{b1, b2, b3}, V.WObj{}), ih_v, ih_r)
    case V.JSpan{+b1, +b2} V.WVal{}:
      {==}
    case V.JSpan{+b1, +b2} V.WArr{}:
      {==}
    case V.JSpan{+b1, +b2} V.WObj{}:
      dens_more(kk, M4.tj_r(vv, V.WVal{}), M4.tj_r(V.JSpan{b1, b2}, V.WObj{}), ih_v, ih_r)
    case V.JBind{+b1, +b2, +b3, +b4} V.WVal{}:
      {==}
    case V.JBind{+b1, +b2, +b3, +b4} V.WArr{}:
      {==}
    case V.JBind{+b1, +b2, +b3, +b4} V.WObj{}:
      dens_more(kk, M4.tj_r(vv, V.WVal{}), M4.tj_r(V.JBind{b1, b2, b3, b4}, V.WObj{}), ih_v, ih_r)

# dens_tj for an object cell whose key is a span, by what follows it
law dens_bind_r:
  for rr: V.Json
  for sh: V.Shape
  for +src: String
  for +nn: U32
  for +vv: V.Json
  for ih_v: {M2.dens(M4.tj_r(vv, V.WVal{})) == M4.tj_r(vv, V.WVal{}) : List<&2, Lex.Tok>}
  for ih_r: {M2.dens(M4.tj_r(rr, V.WObj{})) == M4.tj_r(rr, V.WObj{}) : List<&2, Lex.Tok>}
  {M2.dens(M4.tj_r(V.JBind{src, nn, vv, rr}, sh)) == M4.tj_r(V.JBind{src, nn, vv, rr}, sh) : List<&2, Lex.Tok>}

def dens_bind_r(rr, sh, src, nn, vv, ih_v, ih_r):
  match rr sh:
    case V.JNull{} V.WVal{}:
      {==}
    case V.JNull{} V.WArr{}:
      {==}
    case V.JNull{} V.WObj{}:
      dens_more(skey(src, nn), M4.tj_r(vv, V.WVal{}), M4.tj_r(V.JNull{}, V.WObj{}), ih_v, ih_r)
    case V.JBool{+b1} V.WVal{}:
      {==}
    case V.JBool{+b1} V.WArr{}:
      {==}
    case V.JBool{+b1} V.WObj{}:
      dens_more(skey(src, nn), M4.tj_r(vv, V.WVal{}), M4.tj_r(V.JBool{b1}, V.WObj{}), ih_v, ih_r)
    case V.JNum{+b1} V.WVal{}:
      {==}
    case V.JNum{+b1} V.WArr{}:
      {==}
    case V.JNum{+b1} V.WObj{}:
      dens_more(skey(src, nn), M4.tj_r(vv, V.WVal{}), M4.tj_r(V.JNum{b1}, V.WObj{}), ih_v, ih_r)
    case V.JStr{+b1} V.WVal{}:
      {==}
    case V.JStr{+b1} V.WArr{}:
      {==}
    case V.JStr{+b1} V.WObj{}:
      dens_more(skey(src, nn), M4.tj_r(vv, V.WVal{}), M4.tj_r(V.JStr{b1}, V.WObj{}), ih_v, ih_r)
    case V.JArr{+b1} V.WVal{}:
      {==}
    case V.JArr{+b1} V.WArr{}:
      {==}
    case V.JArr{+b1} V.WObj{}:
      dens_more(skey(src, nn), M4.tj_r(vv, V.WVal{}), M4.tj_r(V.JArr{b1}, V.WObj{}), ih_v, ih_r)
    case V.JObj{+b1} V.WVal{}:
      {==}
    case V.JObj{+b1} V.WArr{}:
      {==}
    case V.JObj{+b1} V.WObj{}:
      dens_more(skey(src, nn), M4.tj_r(vv, V.WVal{}), M4.tj_r(V.JObj{b1}, V.WObj{}), ih_v, ih_r)
    case V.JNil{} V.WVal{}:
      {==}
    case V.JNil{} V.WArr{}:
      {==}
    case V.JNil{} V.WObj{}:
      dens_key(skey(src, nn), M4.tj_r(vv, V.WVal{}), ih_v)
    case V.JCons{+b1, +b2} V.WVal{}:
      {==}
    case V.JCons{+b1, +b2} V.WArr{}:
      {==}
    case V.JCons{+b1, +b2} V.WObj{}:
      dens_more(skey(src, nn), M4.tj_r(vv, V.WVal{}), M4.tj_r(V.JCons{b1, b2}, V.WObj{}), ih_v, ih_r)
    case V.JPair{+b1, +b2, +b3} V.WVal{}:
      {==}
    case V.JPair{+b1, +b2, +b3} V.WArr{}:
      {==}
    case V.JPair{+b1, +b2, +b3} V.WObj{}:
      dens_more(skey(src, nn), M4.tj_r(vv, V.WVal{}), M4.tj_r(V.JPair{b1, b2, b3}, V.WObj{}), ih_v, ih_r)
    case V.JSpan{+b1, +b2} V.WVal{}:
      {==}
    case V.JSpan{+b1, +b2} V.WArr{}:
      {==}
    case V.JSpan{+b1, +b2} V.WObj{}:
      dens_more(skey(src, nn), M4.tj_r(vv, V.WVal{}), M4.tj_r(V.JSpan{b1, b2}, V.WObj{}), ih_v, ih_r)
    case V.JBind{+b1, +b2, +b3, +b4} V.WVal{}:
      {==}
    case V.JBind{+b1, +b2, +b3, +b4} V.WArr{}:
      {==}
    case V.JBind{+b1, +b2, +b3, +b4} V.WObj{}:
      dens_more(skey(src, nn), M4.tj_r(vv, V.WVal{}), M4.tj_r(V.JBind{b1, b2, b3, b4}, V.WObj{}), ih_v, ih_r)

# a value's tokens hold no spans
law dens_tjr:
  for +val: V.Json
  for +sh: V.Shape
  {M2.dens(M4.tj_r(val, sh)) == M4.tj_r(val, sh) : List<&2, Lex.Tok>}

def dens_tjr(val, sh):
  match val:
    case V.JNull{}:
      match sh:
        case V.WVal{}:
          {==}
        case V.WArr{}:
          {==}
        case V.WObj{}:
          {==}
    case V.JBool{bb}:
      dens_bool_r(bb, sh)
    case V.JNum{raw}:
      match sh:
        case V.WVal{}:
          {==}
        case V.WArr{}:
          {==}
        case V.WObj{}:
          {==}
    case V.JStr{txt}:
      match sh:
        case V.WVal{}:
          {==}
        case V.WArr{}:
          {==}
        case V.WObj{}:
          {==}
    case V.JArr{+items}:
      match sh:
        case V.WVal{}:
          Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, yy => Lex.TOpenArr{} <> yy, M2.dens(List.append(&2, Lex.Tok,
            M4.tj_r(items, V.WArr{}), [Lex.TCloseArr{}])), List.append(&2, Lex.Tok, M4.tj_r(items, V.WArr{}),
              [Lex.TCloseArr{}]),
            Equal.trans(List<&2, Lex.Tok>, M2.dens(List.append(&2, Lex.Tok, M4.tj_r(items, V.WArr{}),
                [Lex.TCloseArr{}])),
              List.append(&2, Lex.Tok, M2.dens(M4.tj_r(items, V.WArr{})), [Lex.TCloseArr{}]), List.append(&2, Lex.Tok,
              M4.tj_r(items, V.WArr{}), [Lex.TCloseArr{}]),
              M1.dens_app(M4.tj_r(items, V.WArr{}), [Lex.TCloseArr{}]),
              app_cong(M2.dens(M4.tj_r(items, V.WArr{})), M4.tj_r(items, V.WArr{}), [Lex.TCloseArr{}],
                  [Lex.TCloseArr{}],
                dens_tjr(items, V.WArr{}), {==})))
        case V.WArr{}:
          {==}
        case V.WObj{}:
          {==}
    case V.JObj{+pairs}:
      match sh:
        case V.WVal{}:
          Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, yy => Lex.TOpenObj{} <> yy, M2.dens(List.append(&2, Lex.Tok,
            M4.tj_r(pairs, V.WObj{}), [Lex.TCloseObj{}])), List.append(&2, Lex.Tok, M4.tj_r(pairs, V.WObj{}),
              [Lex.TCloseObj{}]),
            Equal.trans(List<&2, Lex.Tok>, M2.dens(List.append(&2, Lex.Tok, M4.tj_r(pairs, V.WObj{}),
                [Lex.TCloseObj{}])),
              List.append(&2, Lex.Tok, M2.dens(M4.tj_r(pairs, V.WObj{})), [Lex.TCloseObj{}]), List.append(&2, Lex.Tok,
              M4.tj_r(pairs, V.WObj{}), [Lex.TCloseObj{}]),
              M1.dens_app(M4.tj_r(pairs, V.WObj{}), [Lex.TCloseObj{}]),
              app_cong(M2.dens(M4.tj_r(pairs, V.WObj{})), M4.tj_r(pairs, V.WObj{}), [Lex.TCloseObj{}],
                  [Lex.TCloseObj{}],
                dens_tjr(pairs, V.WObj{}), {==})))
        case V.WArr{}:
          {==}
        case V.WObj{}:
          {==}
    case V.JNil{}:
      match sh:
        case V.WVal{}:
          {==}
        case V.WArr{}:
          {==}
        case V.WObj{}:
          {==}
    case V.JCons{+hd, +tl}:
      dens_cons_r(tl, sh, hd, dens_tjr(hd, V.WVal{}), dens_tjr(tl, V.WArr{}))
    case V.JPair{+kk, +vv, +rr}:
      dens_pair_r(rr, sh, kk, vv, dens_tjr(vv, V.WVal{}), dens_tjr(rr, V.WObj{}))
    case V.JSpan{src, nn}:
      match sh:
        case V.WVal{}:
          {==}
        case V.WArr{}:
          {==}
        case V.WObj{}:
          {==}
    case V.JBind{+src, +nn, +vv, +rr}:
      dens_bind_r(rr, sh, src, nn, vv, dens_tjr(vv, V.WVal{}), dens_tjr(rr, V.WObj{}))

# a value's tokens are already their den
law dens_tj:
  for +val: V.Json
  for +sh: V.Shape
  {M2.dens(M2.tj(val, sh)) == M2.tj(val, sh) : List<&2, Lex.Tok>}

def dens_tj(val, sh):
  Equal.trans(List<&2, Lex.Tok>, M2.dens(M2.tj(val, sh)), M2.dens(M4.tj_r(fxv(val, sh), sh)), M2.tj(val, sh),
      Equal.cong(List<&2,
    Lex.Tok>, List<&2, Lex.Tok>, zz => M2.dens(zz), M2.tj(val, sh), M4.tj_r(fxv(val, sh), sh), tj_fx(val, sh)),
    Equal.trans(List<&2, Lex.Tok>, M2.dens(M4.tj_r(fxv(val, sh), sh)), M4.tj_r(fxv(val, sh), sh), M2.tj(val, sh),
        dens_tjr(fxv(val,
    sh), sh), Equal.sym(List<&2, Lex.Tok>, M2.tj(val, sh), M4.tj_r(fxv(val, sh), sh), tj_fx(val, sh))))
