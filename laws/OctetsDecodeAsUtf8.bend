# Octets are read as UTF-8 one at a time (`Utf8.step`), and as text they are
# the characters these steps give (`Utf8.text`). Between characters an octet
# is what RFC 3629 §4 and Unicode's Table 3-7 make of it: a character of
# ASCII, the first octet of a sequence, whose second has to be in a range of
# its own and any after that 80 to BF, or neither, which is one U+FFFD. An
# octet that goes on with a sequence adds its six low bits, and the last one
# ends it with its character. An octet that does not, or the end, cuts the
# sequence short: what there was of it is one U+FFFD (Unicode §3.9,
# substitution of maximal subparts), and the octet is read again between
# characters.
import Base
import ../src/utf8.bend as Utf8

# LAW: octets as text are read from between characters
law text_starts:
  for octets: List<&2, U32>
  {Utf8.text(octets) == Utf8.text.go(octets, Utf8.Whole{}) : String}

# LAW: one at a time, in order
law text_goes:
  for octet: U32
  for +octets: List<&2, U32>
  for st: Utf8.Utf
  {Utf8.text.go(octet <> octets, st) == Utf8.text.on(Utf8.step(st, octet), st => Utf8.text.go(octets, st)) : String}

# LAW: the characters of a step stand before those of the octets after it
law step_first:
  for chars: String
  for st: Utf8.Utf
  for -rest: Utf8.Utf -> String
  {Utf8.text.on(Utf8.Step{chars, st}, rest) == chars ++ rest(st) : String}

# LAW: between characters, the end adds nothing: an octet that is a character
# is the text of that character
law end_whole:
  for +octet: U32
  for e: {Utf8.Ascii{} == Utf8.lead(octet) : Utf8.Lead}
  {Utf8.text([octet]) == SCon{Chr{octet}, ""} : String}

# LAW (Unicode §3.9): a sequence the end cuts short is one U+FFFD
law end_part:
  for cp: U32
  for left: Nat
  for lo: U32
  for hi: U32
  {Utf8.text.go([], Utf8.Part{cp, left, lo, hi}) == SCon{Chr{65533}, ""} : String}

# --- between characters ---

# LAW: an octet that is a character gives that character
law step_ascii:
  for +octet: U32
  for e: {Utf8.Ascii{} == Utf8.lead(octet) : Utf8.Lead}
  {Utf8.step(Utf8.Whole{}, octet) == Utf8.Step{SCon{Chr{octet}, ""}, Utf8.Whole{}} : Utf8.Step}

# LAW (Unicode §3.9): one that starts no sequence gives U+FFFD
law step_stray:
  for +octet: U32
  for e: {Utf8.Stray{} == Utf8.lead(octet) : Utf8.Lead}
  {Utf8.step(Utf8.Whole{}, octet) == Utf8.Step{SCon{Chr{65533}, ""}, Utf8.Whole{}} : Utf8.Step}

# LAW: one that starts a sequence gives nothing yet
law step_opens:
  for +octet: U32
  for +cp: U32
  for +left: Nat
  for +lo: U32
  for +hi: U32
  for e: {Utf8.Opens{cp, left, lo, hi} == Utf8.lead(octet) : Utf8.Lead}
  {Utf8.step(Utf8.Whole{}, octet) == Utf8.Step{"", Utf8.Part{cp, left, lo, hi}} : Utf8.Step}

# --- in a sequence ---

# LAW (RFC 3629 §3): the last octet that is needed ends the character
law step_last:
  for +cp: U32
  for +lo: U32
  for +hi: U32
  for +octet: U32
  for e: {True{} == Bool.and(U32.is_le(lo, octet), U32.is_le(octet, hi)) : Bool}
  {Utf8.step(Utf8.Part{cp, 0n, lo, hi}, octet)
    == Utf8.Step{SCon{Chr{U32.or(U32.shln(cp, 6n), U32.and(octet, 63))}, ""}, Utf8.Whole{}} : Utf8.Step}

# LAW (RFC 3629 §3): one before it adds its bits, and the next has to be 80
# to BF
law step_more:
  for +cp: U32
  for +left: Nat
  for +lo: U32
  for +hi: U32
  for +octet: U32
  for e: {True{} == Bool.and(U32.is_le(lo, octet), U32.is_le(octet, hi)) : Bool}
  {Utf8.step(Utf8.Part{cp, 1n+left, lo, hi}, octet)
    == Utf8.Step{"", Utf8.Part{U32.or(U32.shln(cp, 6n), U32.and(octet, 63)), left, 128, 191}} : Utf8.Step}

# LAW (Unicode §3.9): one out of the range cuts the sequence short, which is
# one U+FFFD, and is read again between characters
law step_cut:
  for +cp: U32
  for +left: Nat
  for +lo: U32
  for +hi: U32
  for +octet: U32
  for e: {False{} == Bool.and(U32.is_le(lo, octet), U32.is_le(octet, hi)) : Bool}
  {Utf8.step(Utf8.Part{cp, left, lo, hi}, octet) == Utf8.step.cut(Utf8.step(Utf8.Whole{}, octet)) : Utf8.Step}

# LAW: that U+FFFD stands before what the octet gives
law cut_first:
  for chars: String
  for st: Utf8.Utf
  {Utf8.step.cut(Utf8.Step{chars, st}) == Utf8.Step{SCon{Chr{65533}, chars}, st} : Utf8.Step}

# --- what an octet between characters is (RFC 3629 §4, Unicode Table 3-7) ---

# LAW: 00 to 7F is a character by itself
law lead_ascii:
  for +octet: U32
  for e1: {True{} == U32.is_lt(octet, 128) : Bool}
  {Utf8.lead(octet) == Utf8.Ascii{} : Utf8.Lead}

# LAW: 80 to C1 starts no sequence
law lead_low:
  for +octet: U32
  for e1: {False{} == U32.is_lt(octet, 128) : Bool}
  for e2: {True{} == U32.is_lt(octet, 194) : Bool}
  {Utf8.lead(octet) == Utf8.Stray{} : Utf8.Lead}

# LAW: C2 to DF starts one of two octets, the second 80 to BF
law lead_two:
  for +octet: U32
  for e1: {False{} == U32.is_lt(octet, 128) : Bool}
  for e2: {False{} == U32.is_lt(octet, 194) : Bool}
  for e3: {True{} == U32.is_lt(octet, 224) : Bool}
  {Utf8.lead(octet) == Utf8.Opens{U32.and(octet, 31), 0n, 128, 191} : Utf8.Lead}

# LAW: E0 starts one of three, the second A0 to BF
law lead_e0:
  for +octet: U32
  for e1: {False{} == U32.is_lt(octet, 128) : Bool}
  for e2: {False{} == U32.is_lt(octet, 194) : Bool}
  for e3: {False{} == U32.is_lt(octet, 224) : Bool}
  for e4: {True{} == U32.is_eq(octet, 224) : Bool}
  {Utf8.lead(octet) == Utf8.Opens{0, 1n, 160, 191} : Utf8.Lead}

# LAW: E1 to EC start one of three, the second 80 to BF
law lead_e1:
  for +octet: U32
  for e1: {False{} == U32.is_lt(octet, 128) : Bool}
  for e2: {False{} == U32.is_lt(octet, 194) : Bool}
  for e3: {False{} == U32.is_lt(octet, 224) : Bool}
  for e4: {False{} == U32.is_eq(octet, 224) : Bool}
  for e5: {True{} == U32.is_lt(octet, 237) : Bool}
  {Utf8.lead(octet) == Utf8.Opens{U32.and(octet, 15), 1n, 128, 191} : Utf8.Lead}

# LAW: ED starts one of three, the second 80 to 9F, as the rest would be
# surrogates
law lead_ed:
  for +octet: U32
  for e1: {False{} == U32.is_lt(octet, 128) : Bool}
  for e2: {False{} == U32.is_lt(octet, 194) : Bool}
  for e3: {False{} == U32.is_lt(octet, 224) : Bool}
  for e4: {False{} == U32.is_eq(octet, 224) : Bool}
  for e5: {False{} == U32.is_lt(octet, 237) : Bool}
  for e6: {True{} == U32.is_eq(octet, 237) : Bool}
  {Utf8.lead(octet) == Utf8.Opens{13, 1n, 128, 159} : Utf8.Lead}

# LAW: EE and EF start one of three, the second 80 to BF
law lead_ee:
  for +octet: U32
  for e1: {False{} == U32.is_lt(octet, 128) : Bool}
  for e2: {False{} == U32.is_lt(octet, 194) : Bool}
  for e3: {False{} == U32.is_lt(octet, 224) : Bool}
  for e4: {False{} == U32.is_eq(octet, 224) : Bool}
  for e5: {False{} == U32.is_lt(octet, 237) : Bool}
  for e6: {False{} == U32.is_eq(octet, 237) : Bool}
  for e7: {True{} == U32.is_lt(octet, 240) : Bool}
  {Utf8.lead(octet) == Utf8.Opens{U32.and(octet, 15), 1n, 128, 191} : Utf8.Lead}

# LAW: F0 starts one of four, the second 90 to BF
law lead_f0:
  for +octet: U32
  for e1: {False{} == U32.is_lt(octet, 128) : Bool}
  for e2: {False{} == U32.is_lt(octet, 194) : Bool}
  for e3: {False{} == U32.is_lt(octet, 224) : Bool}
  for e4: {False{} == U32.is_eq(octet, 224) : Bool}
  for e5: {False{} == U32.is_lt(octet, 237) : Bool}
  for e6: {False{} == U32.is_eq(octet, 237) : Bool}
  for e7: {False{} == U32.is_lt(octet, 240) : Bool}
  for e8: {True{} == U32.is_eq(octet, 240) : Bool}
  {Utf8.lead(octet) == Utf8.Opens{0, 2n, 144, 191} : Utf8.Lead}

# LAW: F1 to F3 start one of four, the second 80 to BF
law lead_f1:
  for +octet: U32
  for e1: {False{} == U32.is_lt(octet, 128) : Bool}
  for e2: {False{} == U32.is_lt(octet, 194) : Bool}
  for e3: {False{} == U32.is_lt(octet, 224) : Bool}
  for e4: {False{} == U32.is_eq(octet, 224) : Bool}
  for e5: {False{} == U32.is_lt(octet, 237) : Bool}
  for e6: {False{} == U32.is_eq(octet, 237) : Bool}
  for e7: {False{} == U32.is_lt(octet, 240) : Bool}
  for e8: {False{} == U32.is_eq(octet, 240) : Bool}
  for e9: {True{} == U32.is_lt(octet, 244) : Bool}
  {Utf8.lead(octet) == Utf8.Opens{U32.and(octet, 7), 2n, 128, 191} : Utf8.Lead}

# LAW: F4 starts one of four, the second 80 to 8F, up to U+10FFFF
law lead_f4:
  for +octet: U32
  for e1: {False{} == U32.is_lt(octet, 128) : Bool}
  for e2: {False{} == U32.is_lt(octet, 194) : Bool}
  for e3: {False{} == U32.is_lt(octet, 224) : Bool}
  for e4: {False{} == U32.is_eq(octet, 224) : Bool}
  for e5: {False{} == U32.is_lt(octet, 237) : Bool}
  for e6: {False{} == U32.is_eq(octet, 237) : Bool}
  for e7: {False{} == U32.is_lt(octet, 240) : Bool}
  for e8: {False{} == U32.is_eq(octet, 240) : Bool}
  for e9: {False{} == U32.is_lt(octet, 244) : Bool}
  for e10: {True{} == U32.is_eq(octet, 244) : Bool}
  {Utf8.lead(octet) == Utf8.Opens{4, 2n, 128, 143} : Utf8.Lead}

# LAW: F5 and up starts no sequence
law lead_high:
  for +octet: U32
  for e1: {False{} == U32.is_lt(octet, 128) : Bool}
  for e2: {False{} == U32.is_lt(octet, 194) : Bool}
  for e3: {False{} == U32.is_lt(octet, 224) : Bool}
  for e4: {False{} == U32.is_eq(octet, 224) : Bool}
  for e5: {False{} == U32.is_lt(octet, 237) : Bool}
  for e6: {False{} == U32.is_eq(octet, 237) : Bool}
  for e7: {False{} == U32.is_lt(octet, 240) : Bool}
  for e8: {False{} == U32.is_eq(octet, 240) : Bool}
  for e9: {False{} == U32.is_lt(octet, 244) : Bool}
  for e10: {False{} == U32.is_eq(octet, 244) : Bool}
  {Utf8.lead(octet) == Utf8.Stray{} : Utf8.Lead}
