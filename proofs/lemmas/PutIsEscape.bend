# that src/print.bend's escape.put, which puts a character that stands for
# itself straight on, gives what escape.char gives, turned around onto the text
import Base
import ../../src/print.bend as Print
import ../QuoteEscapesExactly.bend as Q
import ../../laws/QuoteEscapesExactly.bend as Quote
import ../../laws/defs/CursorAndNumberRules.bend as D1
import ./ArrayLength.bend as M1
import ../../src/facts/words.bend as Words

# a scalar value is not a non-scalar one
def is_scalar(bb: Bool, ee: {Bool.not(bb) == True{} : Bool}) -> {bb == False{} : Bool}:
  match bb:
    case False{}:
      {==}
    case True{}:
      Equal.sym(Bool, False{}, True{}, ee)

# a character that is not k, as its code is not
def not_char(
  +cp: U32,
  +kk: U32,
  ne: {U32.is_eq(cp, kk) == False{} : Bool},
  refl: {U32.is_eq(kk, kk) == True{} : Bool}
) -> {Chr{cp} != Chr{kk} : Char}:
  eq => M1.true_false(Equal.trans(Bool, True{}, U32.is_eq(cp, kk), False{},
    Equal.trans(Bool, True{}, U32.is_eq(kk, kk), U32.is_eq(cp, kk), Equal.sym(Bool, U32.is_eq(kk, kk), True{}, refl),
      Equal.cong(Char, Bool, xx => U32.is_eq(Char.to_u32(xx), kk), Chr{kk}, Chr{cp},
        Equal.sym(Char, Chr{cp}, Chr{kk}, eq))), ne))

# a character no test asks about is put as its own text
law last:
  for sc: Bool
  for +cp: U32
  for +out: String
  for es: {Print.scalar(cp) == sc : Bool}
  for +n32: {U32.is_lt(cp, 32) == False{} : Bool}
  for n34: {U32.is_eq(cp, 34) == False{} : Bool}
  for n92: {U32.is_eq(cp, 92) == False{} : Bool}
  {Print.escape.put.plain(sc, Chr{cp}, out) == String.reverse.go(Print.escape.char(Chr{cp}), out) : String}

def last(sc, cp, out, es, n32, n34, n92):
  match sc:
    case False{}:
      {==}
    case True{}:
      own = Quote.esc_plain(Chr{cp}, is_scalar(D1.non_scalar(cp), es), n32, not_char(cp, 34, n34, {==}),
        not_char(cp, 92, n92, {==}))
      %Equal.sym(String, Print.escape.char(Chr{cp}), String.from_list([Chr{cp}]), own) :
        {SCon{Chr{cp}, out} == String.reverse.go(_, out) : String}
      {==}

# a control is not the quotation mark
def not_34(+cp: U32, h_ctl: {U32.is_lt(cp, 32) == True{} : Bool}) -> {U32.is_eq(cp, 34) == False{} : Bool}:
  Q.neq_at(cp, 34, U32.is_eq(cp, 34), {==}, cc => Q.ctl_clash(34, cp, h_ctl, {==}, Equal.sym(U32, cp, 34, cc)))

# nor the backslash
def not_92(+cp: U32, h_ctl: {U32.is_lt(cp, 32) == True{} : Bool}) -> {U32.is_eq(cp, 92) == False{} : Bool}:
  Q.neq_at(cp, 92, U32.is_eq(cp, 92), {==}, cc => Q.ctl_clash(92, cp, h_ctl, {==}, Equal.sym(U32, cp, 92, cc)))

# the control U+000C, or one of those after it
law ff:
  for bb: Bool
  for +cp: U32
  for +out: String
  for eb: {U32.is_eq(cp, 12) == bb : Bool}
  for +h_ctl: {U32.is_lt(cp, 32) == True{} : Bool}
  for n10: {U32.is_eq(cp, 10) == False{} : Bool}
  for n9: {U32.is_eq(cp, 9) == False{} : Bool}
  for n13: {U32.is_eq(cp, 13) == False{} : Bool}
  for n8: {U32.is_eq(cp, 8) == False{} : Bool}
  {Print.escape.put.ff(bb, cp, out) == String.reverse.go(Print.escape.char(Chr{cp}), out) : String}

def ff(bb, cp, out, eb, h_ctl, n10, n9, n13, n8):
  match bb:
    case True{}:
      +same = Words.ueq(cp, 12, eb)
      %Equal.sym(U32, cp, 12, same) :
        {Print.escape.put.ff(True{}, _, out) == String.reverse.go(Print.escape.char(Chr{_}), out) : String}
      {==}
    case False{}:
      plain = Q.no_short(cp, Chr{cp}, not_34(cp, h_ctl), not_92(cp, h_ctl), n8, eb, n10, n13, n9)
      esc = Equal.trans(String, Print.escape.plain(cp, Chr{cp}), Print.escape.rest(cp, Chr{cp}), Print.escape.u(cp),
        plain, Equal.cong(Bool, String, zz => Print.escape.rest.go(cp, Chr{cp}, zz), U32.is_lt(cp, 32), True{}, h_ctl))
      %Equal.sym(Bool, Print.scalar(cp), True{}, Q.ctl_scalar(cp, h_ctl)) :
        {String.reverse.go(Print.escape.u(cp), out)
          == String.reverse.go(Print.escape.scalar(cp, Chr{cp}, _), out) : String}
      %Equal.sym(String, Print.escape.plain(cp, Chr{cp}), Print.escape.u(cp), esc) :
        {String.reverse.go(Print.escape.u(cp), out) == String.reverse.go(_, out) : String}
      {==}

# the control U+0008, or one of those after it
law bs:
  for bb: Bool
  for +cp: U32
  for +out: String
  for eb: {U32.is_eq(cp, 8) == bb : Bool}
  for +h_ctl: {U32.is_lt(cp, 32) == True{} : Bool}
  for n10: {U32.is_eq(cp, 10) == False{} : Bool}
  for n9: {U32.is_eq(cp, 9) == False{} : Bool}
  for n13: {U32.is_eq(cp, 13) == False{} : Bool}
  {Print.escape.put.bs(bb, cp, out) == String.reverse.go(Print.escape.char(Chr{cp}), out) : String}

def bs(bb, cp, out, eb, h_ctl, n10, n9, n13):
  match bb:
    case True{}:
      +same = Words.ueq(cp, 8, eb)
      %Equal.sym(U32, cp, 8, same) :
        {Print.escape.put.bs(True{}, _, out) == String.reverse.go(Print.escape.char(Chr{_}), out) : String}
      {==}
    case False{}:
      ff(U32.is_eq(cp, 12), cp, out, {==}, h_ctl, n10, n9, n13, eb)

# the control U+000D, or one of those after it
law cr:
  for bb: Bool
  for +cp: U32
  for +out: String
  for eb: {U32.is_eq(cp, 13) == bb : Bool}
  for +h_ctl: {U32.is_lt(cp, 32) == True{} : Bool}
  for n10: {U32.is_eq(cp, 10) == False{} : Bool}
  for n9: {U32.is_eq(cp, 9) == False{} : Bool}
  {Print.escape.put.cr(bb, cp, out) == String.reverse.go(Print.escape.char(Chr{cp}), out) : String}

def cr(bb, cp, out, eb, h_ctl, n10, n9):
  match bb:
    case True{}:
      +same = Words.ueq(cp, 13, eb)
      %Equal.sym(U32, cp, 13, same) :
        {Print.escape.put.cr(True{}, _, out) == String.reverse.go(Print.escape.char(Chr{_}), out) : String}
      {==}
    case False{}:
      bs(U32.is_eq(cp, 8), cp, out, {==}, h_ctl, n10, n9, eb)

# the control U+0009, or one of those after it
law tab:
  for bb: Bool
  for +cp: U32
  for +out: String
  for eb: {U32.is_eq(cp, 9) == bb : Bool}
  for +h_ctl: {U32.is_lt(cp, 32) == True{} : Bool}
  for n10: {U32.is_eq(cp, 10) == False{} : Bool}
  {Print.escape.put.tab(bb, cp, out) == String.reverse.go(Print.escape.char(Chr{cp}), out) : String}

def tab(bb, cp, out, eb, h_ctl, n10):
  match bb:
    case True{}:
      +same = Words.ueq(cp, 9, eb)
      %Equal.sym(U32, cp, 9, same) :
        {Print.escape.put.tab(True{}, _, out) == String.reverse.go(Print.escape.char(Chr{_}), out) : String}
      {==}
    case False{}:
      cr(U32.is_eq(cp, 13), cp, out, {==}, h_ctl, n10, eb)

# the control U+000A, or one of those after it
law lf:
  for bb: Bool
  for +cp: U32
  for +out: String
  for eb: {U32.is_eq(cp, 10) == bb : Bool}
  for +h_ctl: {U32.is_lt(cp, 32) == True{} : Bool}
  {Print.escape.put.lf(bb, cp, out) == String.reverse.go(Print.escape.char(Chr{cp}), out) : String}

def lf(bb, cp, out, eb, h_ctl):
  match bb:
    case True{}:
      +same = Words.ueq(cp, 10, eb)
      %Equal.sym(U32, cp, 10, same) :
        {Print.escape.put.lf(True{}, _, out) == String.reverse.go(Print.escape.char(Chr{_}), out) : String}
      {==}
    case False{}:
      tab(U32.is_eq(cp, 9), cp, out, {==}, h_ctl, eb)

# past the controls and the quotation mark
law back:
  for bb: Bool
  for +cp: U32
  for +out: String
  for eb: {U32.is_eq(cp, 92) == bb : Bool}
  for +n32: {U32.is_lt(cp, 32) == False{} : Bool}
  for n34: {U32.is_eq(cp, 34) == False{} : Bool}
  {Print.escape.put.back(bb, cp, out) == String.reverse.go(Print.escape.char(Chr{cp}), out) : String}

def back(bb, cp, out, eb, n32, n34):
  match bb:
    case True{}:
      +same = Words.ueq(cp, 92, eb)
      %Equal.sym(U32, cp, 92, same) :
        {Print.escape.put.back(True{}, _, out) == String.reverse.go(Print.escape.char(Chr{_}), out) : String}
      {==}
    case False{}:
      last(Print.scalar(cp), cp, out, {==}, n32, n34, eb)

# past the controls
law quote:
  for bb: Bool
  for +cp: U32
  for +out: String
  for eb: {U32.is_eq(cp, 34) == bb : Bool}
  for +n32: {U32.is_lt(cp, 32) == False{} : Bool}
  {Print.escape.put.quote(bb, cp, out) == String.reverse.go(Print.escape.char(Chr{cp}), out) : String}

def quote(bb, cp, out, eb, n32):
  match bb:
    case True{}:
      +same = Words.ueq(cp, 34, eb)
      %Equal.sym(U32, cp, 34, same) :
        {Print.escape.put.quote(True{}, _, out) == String.reverse.go(Print.escape.char(Chr{_}), out) : String}
      {==}
    case False{}:
      back(U32.is_eq(cp, 92), cp, out, {==}, n32, eb)

# any code
law ctl:
  for bb: Bool
  for +cp: U32
  for +out: String
  for eb: {U32.is_lt(cp, 32) == bb : Bool}
  {Print.escape.put.ctl(bb, cp, out) == String.reverse.go(Print.escape.char(Chr{cp}), out) : String}

def ctl(bb, cp, out, eb):
  match bb:
    case True{}:
      lf(U32.is_eq(cp, 10), cp, out, {==}, eb)
    case False{}:
      quote(U32.is_eq(cp, 34), cp, out, {==}, eb)

# escape.put puts escape.char's text on, last char first
law put_is:
  for +ch: Char
  for +out: String
  {Print.escape.put(ch, out) == String.reverse.go(Print.escape.char(ch), out) : String}

def put_is(ch, out):
  match ch:
    case Chr{+cp}:
      ctl(U32.is_lt(cp, 32), cp, out, {==})
