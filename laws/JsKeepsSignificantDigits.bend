# A number's significant digits are its integer and fraction digits, one
# after the other, less the `0`s at their start and at their end, and less
# nothing else: the dropped `0`s put back give the digits exactly, so none is
# lost, changed or moved. What is left neither starts nor ends with a `0`; a
# number of only `0`s has none left. The point stands `up` places into them
# less `down`: `up` counts the integer digits and a positive exponent, `down`
# the `0`s dropped from the start and a negative exponent. So `0.0120e3` has
# the digits `12`, `up` 4 and `down` 2: 0.12 times ten to the 2. The digits
# are the text's own, however many there are: nothing is rounded to the
# digits a double holds
import Base
import ../src/js.bend as J

# --- numbers as JavaScript writes them ---

# whether a text starts with a `0`
def starts_zero(txt: String) -> Bool:
  match txt:
    case SNil{}:
      False{}
    case SCon{ch, _tl}:
      Char.is_eq(ch, '0')

# whether a text ends with a `0`
def ends_zero(txt: String) -> Bool:
  match txt:
    case SNil{}:
      False{}
    case SCon{ch, tl}:
      match tl:
        case SNil{}:
          Char.is_eq(ch, '0')
        case SCon{c2, t2}:
          ends_zero(SCon{c2, t2})

# the digits left of a count and what it left
def rest_of(led: J.Led) -> String:
  match led:
    case J.Led{_zeros, rest}:
      rest

# the `0`s dropped, then what they were dropped from
def put_back(led: J.Led) -> String:
  match led:
    case J.Led{zeros, rest}:
      String.repeat("0", zeros) ++ rest

# LAW: the 0s dropped from the start, put back, give the digits
law lead_keeps:
  for +txt: String
  {put_back(J.lead(txt)) == txt : String}

# LAW: no 0 is left at the start
law lead_start:
  for +txt: String
  {starts_zero(rest_of(J.lead(txt))) == False{} : Bool}

# LAW: the 0s dropped from the end, put back, give the digits
law trail_keeps:
  for +txt: String
  {J.trail(txt) ++ String.repeat("0",
      Nat.sub(String.length(txt), String.length(J.trail(txt)))) == txt : String}

# LAW: no 0 is left at the end
law trail_end:
  for +txt: String
  {ends_zero(J.trail(txt)) == False{} : Bool}

# LAW: dropping the 0s from the end puts none at the start
law trail_start:
  for +txt: String
  for +h: {starts_zero(txt) == False{} : Bool}
  {starts_zero(J.trail(txt)) == False{} : Bool}

# LAW: a positive exponent moves the point right of the integer digits
law sig_up:
  for +int: String
  for +frac: String
  for +exp: Nat
  for +zeros: Nat
  for +rest: String
  for +h: {J.lead(int ++ frac) == J.Led{zeros, rest} : J.Led}
  {J.sig(int, frac, False{}, exp)
    == J.Sig{J.trail(rest), Nat.add(String.length(int), exp), zeros} : J.Sig}

# LAW: a negative exponent moves the point left of the integer digits
law sig_down:
  for +int: String
  for +frac: String
  for +exp: Nat
  for +zeros: Nat
  for +rest: String
  for +h: {J.lead(int ++ frac) == J.Led{zeros, rest} : J.Led}
  {J.sig(int, frac, True{}, exp)
    == J.Sig{J.trail(rest), String.length(int), Nat.add(zeros, exp)} : J.Sig}
