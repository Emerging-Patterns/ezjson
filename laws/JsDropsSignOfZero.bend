# A leading `-` is written before the number, except before a zero: a number
# with no significant digit is `0` whatever its sign, its point and its
# exponent, as `JSON.stringify(-0)` is `0`. Any other number is written with
# its point `up` less `down` places into its digits, or `down` less `up`
# before them, the same with a `-` as without
import Base
import ../src/fixed.bend as F
import ../src/js.bend as J

# --- numbers as JavaScript writes them ---

# LAW: no significant digit is 0, with no sign
law write_zero:
  for +neg: Bool
  for +up: Nat
  for +down: Nat
  {J.write(J.Sig{"", up, down}, neg) == "0" : String}

# LAW: a positive number is its digits, the point up less down places in
law write_plain:
  for +ch: Char
  for +tl: String
  for +up: Nat
  for +down: Nat
  {J.write(J.Sig{SCon{ch, tl}, up, down}, False{})
    == J.layout(Nat.sub(up, down), SCon{ch, tl}, Nat.sub(down, up)) : String}

# LAW: a negative number is - and then the same number without its sign
law write_minus:
  for +ch: Char
  for +tl: String
  for +up: Nat
  for +down: Nat
  {J.write(J.Sig{SCon{ch, tl}, up, down}, True{})
    == "-" ++ J.write(J.Sig{SCon{ch, tl}, up, down}, False{}) : String}

# LAW: a leading minus is the number's sign, and the rest is its parts
law js_text_minus:
  for +txt: String
  {J.text("-" ++ txt) == J.parted(F.parts(txt), True{}) : Maybe<&2, String>}

# LAW: a text that starts with anything else is all parts
law js_text_plain:
  for +ch: Char
  for +tl: String
  for +h: {Char.is_eq(ch, '-') == False{} : Bool}
  {J.text(SCon{ch, tl}) == J.parted(F.parts(SCon{ch, tl}), False{})
    : Maybe<&2, String>}
