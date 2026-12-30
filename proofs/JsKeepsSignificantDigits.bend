# proofs of laws/JsKeepsSignificantDigits.bend
import Base
import ../src/js.bend as J
import ../laws/JsKeepsSignificantDigits.bend as Laws
import ./lemmas/NatArithmetic.bend as N
import ./lemmas/WellFormedCells.bend as W
import ../src/facts/words.bend as Words

# a character that is_eq says is a 0 is one
law js_zero_char:
  for +ch: Char
  for +h: {Char.is_eq(ch, '0') == True{} : Bool}
  {'0' == ch : Char}

def js_zero_char(ch, h):
  match ch:
    case Chr{+xx}:
      Equal.cong(U32, Char, cp => Chr{cp}, 48, xx,
        Equal.sym(U32, xx, 48, Words.ueq(xx, 48, h)))

# one more 0 dropped is one more put back
law js_one_back:
  for +led: J.Led
  {Laws.put_back(J.led.one(led)) == SCon{'0', Laws.put_back(led)} : String}

def js_one_back(led):
  match led:
    case J.Led{_zeros, _rest}:
      {==}

# one more 0 dropped leaves the same digits
law js_one_rest:
  for +led: J.Led
  {Laws.rest_of(J.led.one(led)) == Laws.rest_of(led) : String}

def js_one_rest(led):
  match led:
    case J.Led{_zeros, _rest}:
      {==}

# lead_keeps, with whether the first digit is a 0 named
law js_lead_keeps:
  for zz: Bool
  for +ch: Char
  for +tl: String
  for +h: {Char.is_eq(ch, '0') == zz : Bool}
  for +ih: {Laws.put_back(J.lead(tl)) == tl : String}
  {Laws.put_back(J.lead.at(zz, ch, tl, _u => J.lead(tl))) == SCon{ch, tl}
    : String}

def js_lead_keeps(zz, ch, tl, h, ih):
  match zz:
    case True{}:
      %Equal.sym(String, Laws.put_back(J.led.one(J.lead(tl))),
        SCon{'0', Laws.put_back(J.lead(tl))}, js_one_back(J.lead(tl)))
        : {_ == SCon{ch, tl} : String}
      %Equal.sym(String, Laws.put_back(J.lead(tl)), tl, ih)
        : {SCon{'0', _} == SCon{ch, tl} : String}
      Equal.cong(Char, String, cc => SCon{cc, tl}, '0', ch, js_zero_char(ch, h))
    case False{}:
      {==}

def Laws.lead_keeps(txt):
  match txt:
    case SNil{}:
      {==}
    case SCon{+ch, +tl}:
      js_lead_keeps(Char.is_eq(ch, '0'), ch, tl, {==}, Laws.lead_keeps(tl))

# lead_start, with whether the first digit is a 0 named
law js_lead_start:
  for zz: Bool
  for +ch: Char
  for +tl: String
  for +h: {Char.is_eq(ch, '0') == zz : Bool}
  for +ih: {Laws.starts_zero(Laws.rest_of(J.lead(tl))) == False{} : Bool}
  {Laws.starts_zero(Laws.rest_of(J.lead.at(zz, ch, tl, _u => J.lead(tl))))
    == False{} : Bool}

def js_lead_start(zz, ch, tl, h, ih):
  match zz:
    case True{}:
      %Equal.sym(String, Laws.rest_of(J.led.one(J.lead(tl))),
        Laws.rest_of(J.lead(tl)), js_one_rest(J.lead(tl)))
        : {Laws.starts_zero(_) == False{} : Bool}
      ih
    case False{}:
      h

def Laws.lead_start(txt):
  match txt:
    case SNil{}:
      {==}
    case SCon{+ch, +tl}:
      js_lead_start(Char.is_eq(ch, '0'), ch, tl, {==}, Laws.lead_start(tl))

# trail_keeps, with whether the digit is a 0 and the digits kept after it
# named
law js_trail_keeps:
  for zz: Bool
  for +rest: String
  for +ch: Char
  for +tl: String
  for +h: {Char.is_eq(ch, '0') == zz : Bool}
  for +ih: {rest ++ String.repeat("0",
      Nat.sub(String.length(tl), String.length(rest))) == tl : String}
  {J.trail.at(zz, ch, rest) ++ String.repeat("0",
      Nat.sub(1n+String.length(tl), String.length(J.trail.at(zz, ch, rest))))
    == SCon{ch, tl} : String}

def js_trail_keeps(zz, rest, ch, tl, h, ih):
  match zz rest:
    case True{} SNil{}:
      %js_zero_char(ch, h)
        : {SCon{'0', String.repeat("0", String.length(tl))} == SCon{_, tl}
          : String}
      Equal.cong(String, String, xx => SCon{'0', xx},
        String.repeat("0", String.length(tl)), tl,
        %N.nat_sub_zero(String.length(tl))
          : {String.repeat("0", _) == tl : String}
        ih)
    case True{} SCon{+hd, +t2}:
      Equal.cong(String, String, xx => SCon{ch, xx},
        SCon{hd, t2} ++ String.repeat("0",
          Nat.sub(String.length(tl), String.length(SCon{hd, t2}))), tl, ih)
    case False{} +rst:
      Equal.cong(String, String, xx => SCon{ch, xx},
        rst ++ String.repeat("0",
          Nat.sub(String.length(tl), String.length(rst))), tl, ih)

def Laws.trail_keeps(txt):
  match txt:
    case SNil{}:
      {==}
    case SCon{+ch, +tl}:
      js_trail_keeps(Char.is_eq(ch, '0'), J.trail(tl), ch, tl, {==},
        Laws.trail_keeps(tl))

# trail_end, with whether the digit is a 0 and the digits kept after it named
law js_trail_end:
  for zz: Bool
  for +rest: String
  for +ch: Char
  for +h: {Char.is_eq(ch, '0') == zz : Bool}
  for +ih: {Laws.ends_zero(rest) == False{} : Bool}
  {Laws.ends_zero(J.trail.at(zz, ch, rest)) == False{} : Bool}

def js_trail_end(zz, rest, ch, h, ih):
  match zz rest:
    case True{} SNil{}:
      {==}
    case True{} SCon{hd, t2}:
      ih
    case False{} SNil{}:
      h
    case False{} SCon{hd, t2}:
      ih

def Laws.trail_end(txt):
  match txt:
    case SNil{}:
      {==}
    case SCon{+ch, +tl}:
      js_trail_end(Char.is_eq(ch, '0'), J.trail(tl), ch, {==},
        Laws.trail_end(tl))

def Laws.trail_start(txt, h):
  match txt:
    case SNil{}:
      {==}
    case SCon{+ch, +tl}:
      %Equal.sym(Bool, Char.is_eq(ch, '0'), False{}, h)
        : {Laws.starts_zero(J.trail.at(_, ch, J.trail(tl))) == False{} : Bool}
      h

def Laws.sig_up(int, frac, exp, zeros, rest, h):
  %Equal.sym(J.Led, J.lead(int ++ frac), J.Led{zeros, rest}, h)
    : {J.sig.of(_, String.length(int), False{}, exp)
      == J.Sig{J.trail(rest), Nat.add(String.length(int), exp), zeros} : J.Sig}
  {==}

def Laws.sig_down(int, frac, exp, zeros, rest, h):
  %Equal.sym(J.Led, J.lead(int ++ frac), J.Led{zeros, rest}, h)
    : {J.sig.of(_, String.length(int), True{}, exp)
      == J.Sig{J.trail(rest), String.length(int), Nat.add(zeros, exp)} : J.Sig}
  {==}
