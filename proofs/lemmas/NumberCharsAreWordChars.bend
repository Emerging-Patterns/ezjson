# every character of a JSON number is a word character
import Base
import ../../src/value.bend as V
import ../../src/lex.bend as Lex
import ../../laws/defs/CursorAndNumberRules.bend as D1
import ../../laws/defs/Digit.bend as D2
import ./ArrayLength.bend as M1
import ./LexemeOrder.bend as M2
import ./WellFormedCells.bend as M3
import ./WordLexing.bend as M4
import ../../src/facts/words.bend as Words

# a digit is a word character
law oth_digit:
  for +ch: Char
  for h: {D2.digit(ch) == True{} : Bool}
  {Lex.classify(ch) == Lex.COther{} : Lex.Class}

def oth_digit(ch, h):
  M4.cls_by(ch, xx => V.num.ok.digit(xx), h, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

# digit1-9 is a word character
law oth_digit19:
  for +ch: Char
  for h: {D1.digit19(ch) == True{} : Bool}
  {Lex.classify(ch) == Lex.COther{} : Lex.Class}

def oth_digit19(ch, h):
  M4.cls_by(ch, xx => V.num.ok.lead(xx), h, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

# a character that is one given word code point is a word character
law oth_cp:
  for +ch: Char
  for kk: U32
  for h: {D1.is_cp(ch, kk) == True{} : Bool}
  for hk: {Lex.classify.go(kk) == Lex.COther{} : Lex.Class}
  {Lex.classify(ch) == Lex.COther{} : Lex.Class}

def oth_cp(ch, kk, h, hk):
  match ch:
    case Chr{+uu}:
      eu = Equal.sym(U32, uu, kk, Words.ueq(uu, kk, h))
      %eu : {Lex.classify.go(_) == Lex.COther{} : Lex.Class}
      hk

# an e or E is a word character
law oth_e:
  for +ch: Char
  for h: {D1.is_e(ch) == True{} : Bool}
  {Lex.classify(ch) == Lex.COther{} : Lex.Class}

def oth_e(ch, h):
  M4.cls_by(ch, xx => V.num.ok.expmark(xx), h, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

# a true `when`, by its condition
law when_el:
  for cc: Bool
  for +yy: Bool
  for +nn: Bool
  for pp: Type
  for h: {D1.when(cc, yy, nn) == True{} : Bool}
  for kt: {cc == True{} : Bool} -> {yy == True{} : Bool} -> pp
  for kf: {nn == True{} : Bool} -> pp
  pp

def when_el(cc, _yy, _nn, _pp, h, kt, kf):
  match cc:
    case True{}:
      kt({==}, h)
    case False{}:
      kf(h)

# *DIGIT: word characters
law oth_digits_end:
  for +cs: List<&2, Char>
  for h: {D1.digits_end(cs) == True{} : Bool}
  M4.others(cs)

def oth_digits_end(cs, h):
  match cs:
    case Nil{}:
      Unit{}
    case Con{+hd, +tl}:
      when_el(D2.digit(hd), D1.digits_end(tl), False{}, M4.others(hd <> tl), h,
        ed => et => (oth_digit(hd, ed), oth_digits_end(tl, et)), ef => M2.no(M4.others(hd <> tl), ef))

# 1*DIGIT: word characters
law oth_digits1_end:
  for +cs: List<&2, Char>
  for h: {D1.digits1_end(cs) == True{} : Bool}
  M4.others(cs)

def oth_digits1_end(cs, h):
  match cs:
    case Nil{}:
      M2.no(M4.others([]), h)
    case Con{+hd, +tl}:
      when_el(D2.digit(hd), D1.digits_end(tl), False{}, M4.others(hd <> tl), h,
        ed => et => (oth_digit(hd, ed), oth_digits_end(tl, et)), ef => M2.no(M4.others(hd <> tl), ef))

# an exponent's body: word characters
law oth_exp_body:
  for +cs: List<&2, Char>
  for h: {D1.exp_body(cs) == True{} : Bool}
  M4.others(cs)

def oth_exp_body(cs, h):
  match cs:
    case Nil{}:
      M2.no(M4.others([]), h)
    case Con{+hd, +tl}:
      when_el(D1.is_cp(hd, 43), D1.digits1_end(tl), D1.when(D1.is_cp(hd, 45), D1.digits1_end(tl),
        D1.when(D2.digit(hd), D1.digits_end(tl), False{})), M4.others(hd <> tl), h,
        ec => et => (oth_cp(hd, 43, ec, {==}), oth_digits1_end(tl, et)),
        h2 => when_el(D1.is_cp(hd, 45), D1.digits1_end(tl), D1.when(D2.digit(hd), D1.digits_end(tl),
          False{}), M4.others(hd <> tl), h2,
          ec => et => (oth_cp(hd, 45, ec, {==}), oth_digits1_end(tl, et)),
          h3 => when_el(D2.digit(hd), D1.digits_end(tl), False{}, M4.others(hd <> tl), h3,
            ed => et => (oth_digit(hd, ed), oth_digits_end(tl, et)), ef => M2.no(M4.others(hd <> tl), ef))))

# frac's other digits, then an exponent: word characters
law oth_digits_exp_end:
  for +cs: List<&2, Char>
  for h: {D1.digits_exp_end(cs) == True{} : Bool}
  M4.others(cs)

def oth_digits_exp_end(cs, h):
  match cs:
    case Nil{}:
      Unit{}
    case Con{+hd, +tl}:
      when_el(D2.digit(hd), D1.digits_exp_end(tl), D1.when(D1.is_e(hd), D1.exp_body(tl), False{}),
        M4.others(hd <> tl), h,
        ed => et => (oth_digit(hd, ed), oth_digits_exp_end(tl, et)),
        h2 => when_el(D1.is_e(hd), D1.exp_body(tl), False{}, M4.others(hd <> tl), h2,
          ee => et => (oth_e(hd, ee), oth_exp_body(tl, et)), ef => M2.no(M4.others(hd <> tl), ef)))

# frac's body: word characters
law oth_frac_body:
  for +cs: List<&2, Char>
  for h: {D1.frac_body(cs) == True{} : Bool}
  M4.others(cs)

def oth_frac_body(cs, h):
  match cs:
    case Nil{}:
      M2.no(M4.others([]), h)
    case Con{+hd, +tl}:
      when_el(D2.digit(hd), D1.digits_exp_end(tl), False{}, M4.others(hd <> tl), h,
        ed => et => (oth_digit(hd, ed), oth_digits_exp_end(tl, et)), ef => M2.no(M4.others(hd <> tl), ef))

# after an int of 0: word characters
law oth_zero_rest:
  for +cs: List<&2, Char>
  for h: {D1.zero_rest(cs) == True{} : Bool}
  M4.others(cs)

def oth_zero_rest(cs, h):
  match cs:
    case Nil{}:
      Unit{}
    case Con{+hd, +tl}:
      when_el(D2.digit(hd), False{}, D1.when(D1.is_cp(hd, 46), D1.frac_body(tl), D1.when(D1.is_e(hd),
        D1.exp_body(tl), False{})), M4.others(hd <> tl), h,
        _ed => ef => M2.no(M4.others(hd <> tl), ef),
        h2 => when_el(D1.is_cp(hd, 46), D1.frac_body(tl), D1.when(D1.is_e(hd), D1.exp_body(tl), False{}),
          M4.others(hd <> tl), h2,
          ec => et => (oth_cp(hd, 46, ec, {==}), oth_frac_body(tl, et)),
          h3 => when_el(D1.is_e(hd), D1.exp_body(tl), False{}, M4.others(hd <> tl), h3,
            ee => et => (oth_e(hd, ee), oth_exp_body(tl, et)), ef => M2.no(M4.others(hd <> tl), ef))))

# after digit1-9: word characters
law oth_digits_rest:
  for +cs: List<&2, Char>
  for h: {D1.digits_rest(cs) == True{} : Bool}
  M4.others(cs)

def oth_digits_rest(cs, h):
  match cs:
    case Nil{}:
      Unit{}
    case Con{+hd, +tl}:
      when_el(D2.digit(hd), D1.digits_rest(tl), D1.when(D1.is_cp(hd, 46), D1.frac_body(tl),
        D1.when(D1.is_e(hd), D1.exp_body(tl), False{})), M4.others(hd <> tl), h,
        ed => et => (oth_digit(hd, ed), oth_digits_rest(tl, et)),
        h2 => when_el(D1.is_cp(hd, 46), D1.frac_body(tl), D1.when(D1.is_e(hd), D1.exp_body(tl), False{}),
          M4.others(hd <> tl), h2,
          ec => et => (oth_cp(hd, 46, ec, {==}), oth_frac_body(tl, et)),
          h3 => when_el(D1.is_e(hd), D1.exp_body(tl), False{}, M4.others(hd <> tl), h3,
            ee => et => (oth_e(hd, ee), oth_exp_body(tl, et)), ef => M2.no(M4.others(hd <> tl), ef))))

# int, then frac and exp: word characters
law oth_int_end:
  for +cs: List<&2, Char>
  for h: {D1.int_end(cs) == True{} : Bool}
  M4.others(cs)

def oth_int_end(cs, h):
  match cs:
    case Nil{}:
      M2.no(M4.others([]), h)
    case Con{+hd, +tl}:
      when_el(D1.is_cp(hd, 48), D1.zero_rest(tl), D1.when(D1.digit19(hd), D1.digits_rest(tl), False{}),
        M4.others(hd <> tl),
        h,
        ec => et => (oth_cp(hd, 48, ec, {==}), oth_zero_rest(tl, et)),
        h2 => when_el(D1.digit19(hd), D1.digits_rest(tl), False{}, M4.others(hd <> tl), h2,
          ed => et => (oth_digit19(hd, ed), oth_digits_rest(tl, et)), ef => M2.no(M4.others(hd <> tl), ef)))

# a JSON number: word characters
law oth_number:
  for +cs: List<&2, Char>
  for h: {D1.number(cs) == True{} : Bool}
  M4.others(cs)

def oth_number(cs, h):
  match cs:
    case Nil{}:
      M2.no(M4.others([]), h)
    case Con{+hd, +tl}:
      when_el(D1.is_cp(hd, 45), D1.int_end(tl), D1.int_end(hd <> tl), M4.others(hd <> tl), h,
        ec => et => (oth_cp(hd, 45, ec, {==}), oth_int_end(tl, et)),
        ei => oth_int_end(hd <> tl, ei))

# str_eq_sound, once the first characters' comparison is named: String.eq
# goes on to the rests only when that comparison read as equal
law str_eq_at:
  for b: Bool
  for +xx: U32
  for +yy: U32
  for +t1: String
  for +t2: String
  for eb: {Cmp.is_eq(U32.cmp(xx, yy)) == b : Bool}
  for h: {String.eq.go(t1, t2, b) == True{} : Bool}
  for ih: {String.eq(t1, t2) == True{} : Bool} -> {t1 == t2 : String}
  {SCon{Chr{xx}, t1} == SCon{Chr{yy}, t2} : String}

def str_eq_at(b, xx, yy, t1, t2, eb, h, ih):
  match b:
    case False{}:
      Empty.absurd({SCon{Chr{xx}, t1} == SCon{Chr{yy}, t2} : String}, M2.false_true(h))
    case True{}:
      et = ih(h)
      ex = Words.ueq(xx, yy, eb)
      %ex : {SCon{Chr{xx}, t1} == SCon{Chr{_}, t2} : String}
      %et : {SCon{Chr{xx}, t1} == SCon{Chr{xx}, _} : String}
      {==}

# strings String.eq calls equal are equal
law str_eq_sound:
  for +aa: String
  for +bb: String
  for h: {String.eq(aa, bb) == True{} : Bool}
  {aa == bb : String}

def str_eq_sound(aa, bb, h):
  match aa bb:
    case SNil{} SNil{}:
      {==}
    case SNil{} SCon{h2, t2}:
      Empty.absurd({SNil{} == SCon{h2, t2} : String}, M2.false_true(h))
    case SCon{h1, t1} SNil{}:
      Empty.absurd({SCon{h1, t1} == SNil{} : String}, M2.false_true(h))
    case SCon{Chr{+xx}, +t1} SCon{Chr{+yy}, +t2}:
      str_eq_at(Cmp.is_eq(U32.cmp(xx, yy)), xx, yy, t1, t2, {==}, h, hh => str_eq_sound(t1, t2, hh))

# the literal name null is word characters
def oth_null() -> M4.others(String.to_list("null")):
  ({==}, ({==}, ({==}, ({==}, Unit{}))))

# the literal name true is word characters
def oth_true() -> M4.others(String.to_list("true")):
  ({==}, ({==}, ({==}, ({==}, Unit{}))))

# the literal name false is word characters
def oth_false() -> M4.others(String.to_list("false")):
  ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))

# a literal name or a number is word characters, once the comparisons with
# the three names are named
law lon_oth.at:
  for b1: Bool
  for b2: Bool
  for b3: Bool
  for +w: String
  for e1: {String.eq(w, "null") == b1 : Bool}
  for e2: {String.eq(w, "true") == b2 : Bool}
  for e3: {String.eq(w, "false") == b3 : Bool}
  for h: {Bool.or(b1, Bool.or(b2, Bool.or(b3, D1.number(String.to_list(w))))) == True{} : Bool}
  M4.others(String.to_list(w))

def lon_oth.at(b1, b2, b3, w, e1, e2, e3, h):
  match b1:
    case True{}:
      %Equal.sym(String, w, "null", str_eq_sound(w, "null", e1)) : M4.others(String.to_list(_))
      oth_null()
    case False{}:
      match b2:
        case True{}:
          %Equal.sym(String, w, "true", str_eq_sound(w, "true", e2)) : M4.others(String.to_list(_))
          oth_true()
        case False{}:
          match b3:
            case True{}:
              %Equal.sym(String, w, "false", str_eq_sound(w, "false", e3)) : M4.others(String.to_list(_))
              oth_false()
            case False{}:
              oth_number(String.to_list(w), h)

# a literal name or a number is word characters
law lon_oth:
  for +w: String
  for h: {D1.lit_or_num(w) == True{} : Bool}
  M4.others(String.to_list(w))

def lon_oth(w, h):
  lon_oth.at(String.eq(w, "null"), String.eq(w, "true"), String.eq(w, "false"), w, {==}, {==}, {==}, h)
