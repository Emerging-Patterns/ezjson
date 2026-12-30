# proofs of laws/QuoteEscapesExactly.bend
import Base
import ../src/print.bend as Print
import ../laws/QuoteEscapesExactly.bend as Laws
import ../laws/defs/CursorAndNumberRules.bend as D1
import ./lemmas/ArrayLength.bend as M1
import ./lemmas/ControlEscapes.bend as M4
import ./lemmas/LexemeOrder.bend as M2
import ./lemmas/WellFormedCells.bend as M3
import ../src/facts/words.bend as Words

def Laws.print_non_scalar(ch, h_non):
  ok = Equal.sym(Bool, D1.non_scalar(Char.to_u32(ch)), True{}, h_non)
  %ok : {Print.escape.scalar(Char.to_u32(ch), ch, Bool.not(_))
    == String.from_list([Char.from_u32(65533)]) : String}
  {==}

# a U32 that is not k compares unequal to it, once the answer is named
law neq_at:
  for +cp: U32
  for +kk: U32
  for bb: Bool
  for eb: {U32.is_eq(cp, kk) == bb : Bool}
  for contra: {cp == kk : U32} -> Empty
  {U32.is_eq(cp, kk) == False{} : Bool}

def neq_at(cp, kk, bb, eb, contra):
  match bb:
    case False{}:
      eb
    case True{}:
      Empty.absurd({U32.is_eq(cp, kk) == False{} : Bool}, contra(Words.ueq(cp, kk, eb)))

# a code point of U+0020 or more is none of the controls
law ctl_clash:
  for +uu: U32
  for kk: U32
  for h_kk: {U32.is_lt(kk, 32) == True{} : Bool}
  for h_ctl: {U32.is_lt(uu, 32) == False{} : Bool}
  for ee: {uu == kk : U32}
  Empty

def ctl_clash(uu, kk, h_kk, h_ctl, ee):
  lt = Equal.cong(U32, Bool, xx => U32.is_lt(xx, 32), uu, kk, ee)
  M1.true_false(Equal.trans(Bool, True{}, U32.is_lt(uu, 32), False{},
    Equal.trans(Bool, True{}, U32.is_lt(kk, 32), U32.is_lt(uu, 32), Equal.sym(Bool, U32.is_lt(kk, 32), True{}, h_kk),
      Equal.sym(Bool, U32.is_lt(uu, 32), U32.is_lt(kk, 32), lt)), h_ctl))

# a character that differs from Chr{kk} has a different code
law chr_clash:
  for +uu: U32
  for kk: U32
  for h_ne: {Chr{uu} != Chr{kk} : Char}
  for ee: {uu == kk : U32}
  Empty

def chr_clash(uu, kk, h_ne, ee):
  h_ne(Equal.cong(U32, Char, xx => Chr{xx}, uu, kk, ee))

def Laws.esc_quote(ch, h_eq):
  ec = Equal.sym(Char, ch, '"', h_eq)
  %ec : {Print.escape.char(_) == "\\\"" : String}
  {==}

def Laws.esc_backslash(ch, h_eq):
  ec = Equal.sym(Char, ch, '\\', h_eq)
  %ec : {Print.escape.char(_) == "\\\\" : String}
  {==}

def Laws.esc_b(ch, h_eq):
  ec = Equal.sym(Char, ch, '\u{8}', h_eq)
  %ec : {Print.escape.char(_) == "\\b" : String}
  {==}

def Laws.esc_f(ch, h_eq):
  ec = Equal.sym(Char, ch, '\u{c}', h_eq)
  %ec : {Print.escape.char(_) == "\\f" : String}
  {==}

def Laws.esc_n(ch, h_eq):
  ec = Equal.sym(Char, ch, '\n', h_eq)
  %ec : {Print.escape.char(_) == "\\n" : String}
  {==}

def Laws.esc_r(ch, h_eq):
  ec = Equal.sym(Char, ch, '\r', h_eq)
  %ec : {Print.escape.char(_) == "\\r" : String}
  {==}

def Laws.esc_t(ch, h_eq):
  ec = Equal.sym(Char, ch, '\t', h_eq)
  %ec : {Print.escape.char(_) == "\\t" : String}
  {==}

# a code point that has no short escape is written by the last rule: a
# control as \u00XX, any other as it is
def no_short(
  +uu: U32,
  +ch: Char,
  n34: {U32.is_eq(uu, 34) == False{} : Bool},
  n92: {U32.is_eq(uu, 92) == False{} : Bool},
  n8: {U32.is_eq(uu, 8) == False{} : Bool},
  n12: {U32.is_eq(uu, 12) == False{} : Bool},
  n10: {U32.is_eq(uu, 10) == False{} : Bool},
  n13: {U32.is_eq(uu, 13) == False{} : Bool},
  n9: {U32.is_eq(uu, 9) == False{} : Bool}
) -> {Print.escape.plain(uu, ch) == Print.escape.rest(uu, ch) : String}:
  +rr = {Print.escape.rest(uu, ch) : String}
  +t9 = {Bool.pick(String, U32.is_eq(uu, 9), "\\t", rr) : String}
  +t13 = {Bool.pick(String, U32.is_eq(uu, 13), "\\r", t9) : String}
  +t10 = {Bool.pick(String, U32.is_eq(uu, 10), "\\n", t13) : String}
  +t12 = {Bool.pick(String, U32.is_eq(uu, 12), "\\f", t10) : String}
  +t8 = {Bool.pick(String, U32.is_eq(uu, 8), "\\b", t12) : String}
  +t92 = {Bool.pick(String, U32.is_eq(uu, 92), "\\\\", t8) : String}
  %Equal.sym(Bool, U32.is_eq(uu, 34), False{}, n34) : {Bool.pick(String, _, "\\\"", t92) == rr : String}
  %Equal.sym(Bool, U32.is_eq(uu, 92), False{}, n92) : {Bool.pick(String, _, "\\\\", t8) == rr : String}
  %Equal.sym(Bool, U32.is_eq(uu, 8), False{}, n8) : {Bool.pick(String, _, "\\b", t12) == rr : String}
  %Equal.sym(Bool, U32.is_eq(uu, 12), False{}, n12) : {Bool.pick(String, _, "\\f", t10) == rr : String}
  %Equal.sym(Bool, U32.is_eq(uu, 10), False{}, n10) : {Bool.pick(String, _, "\\n", t13) == rr : String}
  %Equal.sym(Bool, U32.is_eq(uu, 13), False{}, n13) : {Bool.pick(String, _, "\\r", t9) == rr : String}
  %Equal.sym(Bool, U32.is_eq(uu, 9), False{}, n9) : {Bool.pick(String, _, "\\t", rr) == rr : String}
  {==}

def Laws.esc_plain(ch, h_scalar, h_ctl, h_quote, h_back):
  match ch:
    case Chr{+u}:
      %Equal.sym(Bool, D1.non_scalar(u), False{}, h_scalar) :
        {Print.escape.scalar(u, Chr{u}, Bool.not(_)) == String.from_list([Chr{u}]) : String}
      Equal.trans(String, Print.escape.plain(u, Chr{u}), Print.escape.rest(u, Chr{u}), String.from_list([Chr{u}]),
        no_short(u, Chr{u}, neq_at(u, 34, U32.is_eq(u, 34), {==}, cc => chr_clash(u, 34, h_quote, cc)),
          neq_at(u, 92, U32.is_eq(u, 92), {==}, cc => chr_clash(u, 92, h_back, cc)),
          neq_at(u, 8, U32.is_eq(u, 8), {==}, cc => ctl_clash(u, 8, {==}, h_ctl, cc)),
          neq_at(u, 12, U32.is_eq(u, 12), {==}, cc => ctl_clash(u, 12, {==}, h_ctl, cc)),
          neq_at(u, 10, U32.is_eq(u, 10), {==}, cc => ctl_clash(u, 10, {==}, h_ctl, cc)),
          neq_at(u, 13, U32.is_eq(u, 13), {==}, cc => ctl_clash(u, 13, {==}, h_ctl, cc)),
          neq_at(u, 9, U32.is_eq(u, 9), {==}, cc => ctl_clash(u, 9, {==}, h_ctl, cc))),
        Equal.cong(Bool, String, zz => Print.escape.rest.go(u, Chr{u}, zz), U32.is_lt(u, 32), False{}, h_ctl))

# hex_lower's digit of a number
def lower(nn: U32) -> Char:
  Laws.char_at(Laws.hex_lower(), U32.to_nat(nn))

# \u00 and hex_lower's two digits of a control
def u.lower(+uu: U32) -> String:
  "\\u00" ++ String.from_list([lower(U32.div(uu, 16)), lower(U32.mod(uu, 16))])

# the digit print writes for four bits is hex_lower's
def dig_low(nb: M4.Nib) -> {Print.escape.nib(M4.nib.u(nb)) == lower(M4.nib.u(nb)) : Char}:
  match nb:
    case M4.Nib{False{}, False{}, False{}, False{}}:
      {==}
    case M4.Nib{False{}, False{}, False{}, True{}}:
      {==}
    case M4.Nib{False{}, False{}, True{}, False{}}:
      {==}
    case M4.Nib{False{}, False{}, True{}, True{}}:
      {==}
    case M4.Nib{False{}, True{}, False{}, False{}}:
      {==}
    case M4.Nib{False{}, True{}, False{}, True{}}:
      {==}
    case M4.Nib{False{}, True{}, True{}, False{}}:
      {==}
    case M4.Nib{False{}, True{}, True{}, True{}}:
      {==}
    case M4.Nib{True{}, False{}, False{}, False{}}:
      {==}
    case M4.Nib{True{}, False{}, False{}, True{}}:
      {==}
    case M4.Nib{True{}, False{}, True{}, False{}}:
      {==}
    case M4.Nib{True{}, False{}, True{}, True{}}:
      {==}
    case M4.Nib{True{}, True{}, False{}, False{}}:
      {==}
    case M4.Nib{True{}, True{}, False{}, True{}}:
      {==}
    case M4.Nib{True{}, True{}, True{}, False{}}:
      {==}
    case M4.Nib{True{}, True{}, True{}, True{}}:
      {==}

# so a control's escape has hex_lower's two digits
def dig_two(
  +uu: U32,
  +h_lt: {U32.is_lt(uu, 32) == True{} : Bool}
) -> {Print.escape.u(uu) == u.lower(uu) : String}:
  +hi = {Print.escape.nib(U32.div(uu, 16)) : Char}
  +lo = {Print.escape.nib(U32.mod(uu, 16)) : Char}
  eh = M4.ctl.all(_vv => +qq => _rr => {Print.escape.nib(qq) == lower(qq) : Char}, uu, h_lt,
    b4 => _nb => dig_low(M4.hi.nib(b4)))
  el = M4.ctl.all(_vv => _qq => +rr => {Print.escape.nib(rr) == lower(rr) : Char}, uu, h_lt, _b4 => nb => dig_low(nb))
  %eh : {"\\u00" ++ String.from_list([hi, lo]) == "\\u00" ++ String.from_list([_, lower(U32.mod(uu, 16))]) : String}
  %el : {"\\u00" ++ String.from_list([hi, lo]) == "\\u00" ++ String.from_list([hi, _]) : String}
  {==}

# the code point of a control's bits is a scalar value
def ctl_scalar.low(b4: Bool, nb: M4.Nib) -> {Print.scalar(M4.ctl.u(b4, nb)) == True{} : Bool}:
  match nb:
    case M4.Nib{_b0, _b1, _b2, _b3}:
      {==}

# so a control is one
def ctl_scalar(uu: U32, h_lt: {U32.is_lt(uu, 32) == True{} : Bool}) -> {Print.scalar(uu) == True{} : Bool}:
  M4.ctl.all(vv => _qq => _rr => {Print.scalar(vv) == True{} : Bool}, uu, h_lt, b4 => nb => ctl_scalar.low(b4, nb))

# a control without a short escape is written as \u00 and its two digits
def esc_ctl.go(
  +uu: U32,
  +h_ctl: {U32.is_lt(uu, 32) == True{} : Bool},
  h_b: {Chr{uu} != '\u{8}' : Char},
  h_f: {Chr{uu} != '\u{c}' : Char},
  h_n: {Chr{uu} != '\n' : Char},
  h_r: {Chr{uu} != '\r' : Char},
  h_t: {Chr{uu} != '\t' : Char}
) -> {Print.escape.char(Chr{uu}) == u.lower(uu) : String}:
  %Equal.sym(Bool, Print.scalar(uu), True{}, ctl_scalar(uu, h_ctl)) :
    {Print.escape.scalar(uu, Chr{uu}, _) == u.lower(uu) : String}
  Equal.trans(String, Print.escape.plain(uu, Chr{uu}), Print.escape.rest(uu, Chr{uu}), u.lower(uu),
    no_short(uu, Chr{uu},
      neq_at(uu, 34, U32.is_eq(uu, 34), {==}, cc => ctl_clash(34, uu, h_ctl, {==}, Equal.sym(U32, uu, 34, cc))),
      neq_at(uu, 92, U32.is_eq(uu, 92), {==}, cc => ctl_clash(92, uu, h_ctl, {==}, Equal.sym(U32, uu, 92, cc))),
      neq_at(uu, 8, U32.is_eq(uu, 8), {==}, cc => chr_clash(uu, 8, h_b, cc)),
      neq_at(uu, 12, U32.is_eq(uu, 12), {==}, cc => chr_clash(uu, 12, h_f, cc)),
      neq_at(uu, 10, U32.is_eq(uu, 10), {==}, cc => chr_clash(uu, 10, h_n, cc)),
      neq_at(uu, 13, U32.is_eq(uu, 13), {==}, cc => chr_clash(uu, 13, h_r, cc)),
      neq_at(uu, 9, U32.is_eq(uu, 9), {==}, cc => chr_clash(uu, 9, h_t, cc))),
    Equal.trans(String, Print.escape.rest(uu, Chr{uu}), Print.escape.u(uu), u.lower(uu),
      Equal.cong(Bool, String, zz => Print.escape.rest.go(uu, Chr{uu}, zz), U32.is_lt(uu, 32), True{}, h_ctl),
      dig_two(uu, h_ctl)))

def Laws.esc_ctl(ch, h_ctl, h_b, h_f, h_n, h_r, h_t):
  match ch:
    case Chr{+uu}:
      esc_ctl.go(uu, h_ctl, h_b, h_f, h_n, h_r, h_t)
