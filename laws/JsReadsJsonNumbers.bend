# For every text `s`, `num.js(s)` is `None` when `num.ok(s)` is false, and
# also when the digits of its exponent do not fit a U32; for every other
# text it is `Some` of the number written as laws/JsDropsSignOfZero.bend and
# laws/JsPlacesPointAsEcmaScript.bend say, from the digits
# laws/JsKeepsSignificantDigits.bend says. No exponent is an exponent of 0
#
# also rests on: laws/FixedSplitsMantissaAndExponent.bend, which says how a
# text is cut into integer digits, fraction digits and exponent
#
# The reference is ECMA-262's Number::toString, which JSON.stringify and
# RFC 8785 write numbers by. That one is about a double and this one about a
# decimal text, so they are the same text for a number of at most 15
# significant digits (every such decimal is the shortest text of the double
# nearest to it) within a double's range. A longer number keeps all its
# digits here, where JavaScript writes the shortest text of the nearest
# double: `12345678901234567890` is itself here and `12345678901234567000`
# there. That the two agree is a fact about doubles, which ezjson does not
# prove. Nor does it prove that the text written is again a JSON number;
# `num` checks that of any text given to it
import Base
import ../src/value.bend as V
import ../main.bend as Ezjson
import ../src/js.bend as J

# --- numbers as JavaScript writes them ---

# LAW: num.js of a text that is not a JSON number is None
law js_none:
  for +txt: String
  for +h: {V.num.ok(txt) == False{} : Bool}
  {Ezjson.num.js(txt) == None{} : Maybe<&2, String>}

# LAW: num.js of a JSON number is its text as JavaScript writes it
law js_some:
  for +txt: String
  for +h: {V.num.ok(txt) == True{} : Bool}
  {Ezjson.num.js(txt) == J.text(txt) : Maybe<&2, String>}

# LAW: no exponent is an exponent of 0
law exponent_empty:
  for +int: String
  for +frac: String
  for +neg: Bool
  for +minus: Bool
  {J.parted(((int, frac), (neg, "")), minus)
    == Some{J.write(J.sig(int, frac, neg, 0n), minus)} : Maybe<&2, String>}

# LAW: an exponent that fits a U32 moves the point by its value
law exponent_fits:
  for +int: String
  for +frac: String
  for +neg: Bool
  for +ch: Char
  for +tl: String
  for +minus: Bool
  for +kk: U32
  for +h: {U32.read(SCon{ch, tl}) == Some{kk} : Maybe<&2, U32>}
  {J.parted(((int, frac), (neg, SCon{ch, tl})), minus)
    == Some{J.write(J.sig(int, frac, neg, U32.to_nat(kk)), minus)}
    : Maybe<&2, String>}

# LAW: an exponent that does not is refused, not cut short
law exponent_past:
  for +int: String
  for +frac: String
  for +neg: Bool
  for +ch: Char
  for +tl: String
  for +minus: Bool
  for +h: {U32.read(SCon{ch, tl}) == None{} : Maybe<&2, U32>}
  {J.parted(((int, frac), (neg, SCon{ch, tl})), minus) == None{}
    : Maybe<&2, String>}
