# src/utf8: octets as UTF-8 text, one at a time (RFC 3629 §4). What is no
# UTF-8 is U+FFFD, one for each sequence cut short and one for each octet no
# sequence starts with, as Unicode §3.9 has it (laws/OctetsDecodeAsUtf8.bend).
import Base

# where the decoding stands: between characters, or in a sequence, with the
# code point so far, how many octets come after the next, and between which
# two the next has to be
type Utf is Data:
  Whole{}
  Part{cp: U32, left: Nat, lo: U32, hi: U32}

# what an octet between characters is: a character, nothing a sequence starts
# with, or the start of one
type Lead is Data:
  Ascii{}
  Stray{}
  Opens{cp: U32, left: Nat, lo: U32, hi: U32}

# what one octet gives: the characters that end with it, and where the
# decoding stands after it
type Step is Data:
  Step{chars: String, st: Utf}

# F4 (up to U+10FFFF), else F5 and up
def lead.f4(f4: Bool) -> Lead:
  match f4:
    case True{}:
      Opens{4, 2n, 128, 143}
    case False{}:
      Stray{}

# F1 to F3, else F4 and up
def lead.f1(+octet: U32, below: Bool) -> Lead:
  match below:
    case True{}:
      Opens{U32.and(octet, 7), 2n, 128, 191}
    case False{}:
      lead.f4(U32.is_eq(octet, 244))

# F0 (no overlong four-octet form), else F1 and up
def lead.f0(+octet: U32, f0: Bool) -> Lead:
  match f0:
    case True{}:
      Opens{0, 2n, 144, 191}
    case False{}:
      lead.f1(octet, U32.is_lt(octet, 244))

# EE and EF, else F0 and up
def lead.ee(+octet: U32, below: Bool) -> Lead:
  match below:
    case True{}:
      Opens{U32.and(octet, 15), 1n, 128, 191}
    case False{}:
      lead.f0(octet, U32.is_eq(octet, 240))

# ED (no surrogates), else EE and up
def lead.ed(+octet: U32, ed: Bool) -> Lead:
  match ed:
    case True{}:
      Opens{13, 1n, 128, 159}
    case False{}:
      lead.ee(octet, U32.is_lt(octet, 240))

# E1 to EC, else ED and up
def lead.e1(+octet: U32, below: Bool) -> Lead:
  match below:
    case True{}:
      Opens{U32.and(octet, 15), 1n, 128, 191}
    case False{}:
      lead.ed(octet, U32.is_eq(octet, 237))

# E0 (no overlong three-octet form), else E1 and up
def lead.e0(+octet: U32, e0: Bool) -> Lead:
  match e0:
    case True{}:
      Opens{0, 1n, 160, 191}
    case False{}:
      lead.e1(octet, U32.is_lt(octet, 237))

# C2 to DF, else E0 and up
def lead.two(+octet: U32, below: Bool) -> Lead:
  match below:
    case True{}:
      Opens{U32.and(octet, 31), 0n, 128, 191}
    case False{}:
      lead.e0(octet, U32.is_eq(octet, 224))

# 80 to C1 (the octets after a first one, and overlong two-octet forms), else
# C2 and up
def lead.low(+octet: U32, below: Bool) -> Lead:
  match below:
    case True{}:
      Stray{}
    case False{}:
      lead.two(octet, U32.is_lt(octet, 224))

# 00 to 7F, else 80 and up
def lead.ascii(+octet: U32, below: Bool) -> Lead:
  match below:
    case True{}:
      Ascii{}
    case False{}:
      lead.low(octet, U32.is_lt(octet, 194))

# what an octet between characters is
def lead(+octet: U32) -> Lead:
  lead.ascii(octet, U32.is_lt(octet, 128))

# U+FFFD REPLACEMENT CHARACTER
def lost() -> Char:
  Chr{65533}

# an octet between characters, once it is known what it is
def step.lead(octet: U32, ld: Lead) -> Step:
  match ld:
    case Ascii{}:
      Step{SCon{Chr{octet}, ""}, Whole{}}
    case Stray{}:
      Step{SCon{lost(), ""}, Whole{}}
    case Opens{cp, left, lo, hi}:
      Step{"", Part{cp, left, lo, hi}}

# the code point so far with an octet's six low bits after it
def add(cp: U32, octet: U32) -> U32:
  U32.or(U32.shln(cp, 6n), U32.and(octet, 63))

# an octet that goes on with a sequence, which ends or needs more
def step.more(cp: U32, left: Nat) -> Step:
  match left:
    case 0n:
      Step{SCon{Chr{cp}, ""}, Whole{}}
    case 1n+left:
      Step{"", Part{cp, left, 128, 191}}

# a sequence was cut short before what this step gives
def step.cut(st: Step) -> Step:
  match st:
    case Step{chars, st}:
      Step{SCon{lost(), chars}, st}

# an octet in a sequence: it goes on with it, or it is read again as one
# between characters
def step.part(fits: Bool, cp: U32, left: Nat, +octet: U32) -> Step:
  match fits:
    case True{}:
      step.more(add(cp, octet), left)
    case False{}:
      step.cut(step.lead(octet, lead(octet)))

# one octet, from where the decoding stands
def step(st: Utf, +octet: U32) -> Step:
  match st:
    case Whole{}:
      step.lead(octet, lead(octet))
    case Part{cp, left, lo, hi}:
      step.part(Bool.and(U32.is_le(lo, octet), U32.is_le(octet, hi)), cp, left, octet)

# the end of the octets: a sequence is cut short by it
def end(st: Utf) -> String:
  match st:
    case Whole{}:
      ""
    case Part{_, _, _, _}:
      SCon{lost(), ""}

# a step's characters, then those of the octets after it
def text.on(st: Step, rest: Utf -> String) -> String:
  match st:
    case Step{chars, st}:
      String.append(chars, rest(st))

# octets as text, from where the decoding stands
def text.go(octets: List<&2, U32>, st: Utf) -> String:
  match octets:
    case Nil{}:
      end(st)
    case Con{octet, rest}:
      text.on(step(st, octet), st => text.go(rest, st))

# octets as text
def text(octets: List<&2, U32>) -> String:
  text.go(octets, Whole{})
