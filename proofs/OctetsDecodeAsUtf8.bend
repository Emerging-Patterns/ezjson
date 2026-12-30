# proofs of laws/OctetsDecodeAsUtf8.bend
import Base
import ../src/utf8.bend as Utf8
import ../laws/OctetsDecodeAsUtf8.bend as Laws

def Laws.text_starts(_octets):
  {==}

def Laws.text_goes(_octet, _octets, _st):
  {==}

def Laws.step_first(_chars, _st, _rest):
  {==}

def Laws.end_whole(octet, e):
  %e : {Utf8.text.on(Utf8.step.lead(octet, _), st => Utf8.text.go([], st)) == SCon{Chr{octet}, ""} : String}
  {==}

def Laws.end_part(_cp, _left, _lo, _hi):
  {==}

def Laws.step_ascii(octet, e):
  %e : {Utf8.step.lead(octet, _) == Utf8.Step{SCon{Chr{octet}, ""}, Utf8.Whole{}} : Utf8.Step}
  {==}

def Laws.step_stray(octet, e):
  %e : {Utf8.step.lead(octet, _) == Utf8.Step{SCon{Chr{65533}, ""}, Utf8.Whole{}} : Utf8.Step}
  {==}

def Laws.step_opens(octet, cp, left, lo, hi, e):
  %e : {Utf8.step.lead(octet, _) == Utf8.Step{"", Utf8.Part{cp, left, lo, hi}} : Utf8.Step}
  {==}

def Laws.step_last(cp, _lo, _hi, octet, e):
  %e : {Utf8.step.part(_, cp, 0n, octet) ==
    Utf8.Step{SCon{Chr{U32.or(U32.shln(cp, 6n), U32.and(octet, 63))}, ""}, Utf8.Whole{}} : Utf8.Step}
  {==}

def Laws.step_more(cp, left, _lo, _hi, octet, e):
  %e : {Utf8.step.part(_, cp, 1n+left, octet) ==
    Utf8.Step{"", Utf8.Part{U32.or(U32.shln(cp, 6n), U32.and(octet, 63)), left, 128, 191}} : Utf8.Step}
  {==}

def Laws.step_cut(cp, left, _lo, _hi, octet, e):
  %e : {Utf8.step.part(_, cp, left, octet) == Utf8.step.cut(Utf8.step(Utf8.Whole{}, octet)) : Utf8.Step}
  {==}

def Laws.cut_first(_chars, _st):
  {==}

def Laws.lead_ascii(octet, e1):
  %e1 : {Utf8.lead.ascii(octet, _) == Utf8.Ascii{} : Utf8.Lead}
  {==}

def Laws.lead_low(octet, e1, e2):
  %e1 : {Utf8.lead.ascii(octet, _) == Utf8.Stray{} : Utf8.Lead}
  %e2 : {Utf8.lead.low(octet, _) == Utf8.Stray{} : Utf8.Lead}
  {==}

def Laws.lead_two(octet, e1, e2, e3):
  %e1 : {Utf8.lead.ascii(octet, _) == Utf8.Opens{U32.and(octet, 31), 0n, 128, 191} : Utf8.Lead}
  %e2 : {Utf8.lead.low(octet, _) == Utf8.Opens{U32.and(octet, 31), 0n, 128, 191} : Utf8.Lead}
  %e3 : {Utf8.lead.two(octet, _) == Utf8.Opens{U32.and(octet, 31), 0n, 128, 191} : Utf8.Lead}
  {==}

def Laws.lead_e0(octet, e1, e2, e3, e4):
  %e1 : {Utf8.lead.ascii(octet, _) == Utf8.Opens{0, 1n, 160, 191} : Utf8.Lead}
  %e2 : {Utf8.lead.low(octet, _) == Utf8.Opens{0, 1n, 160, 191} : Utf8.Lead}
  %e3 : {Utf8.lead.two(octet, _) == Utf8.Opens{0, 1n, 160, 191} : Utf8.Lead}
  %e4 : {Utf8.lead.e0(octet, _) == Utf8.Opens{0, 1n, 160, 191} : Utf8.Lead}
  {==}

def Laws.lead_e1(octet, e1, e2, e3, e4, e5):
  %e1 : {Utf8.lead.ascii(octet, _) == Utf8.Opens{U32.and(octet, 15), 1n, 128, 191} : Utf8.Lead}
  %e2 : {Utf8.lead.low(octet, _) == Utf8.Opens{U32.and(octet, 15), 1n, 128, 191} : Utf8.Lead}
  %e3 : {Utf8.lead.two(octet, _) == Utf8.Opens{U32.and(octet, 15), 1n, 128, 191} : Utf8.Lead}
  %e4 : {Utf8.lead.e0(octet, _) == Utf8.Opens{U32.and(octet, 15), 1n, 128, 191} : Utf8.Lead}
  %e5 : {Utf8.lead.e1(octet, _) == Utf8.Opens{U32.and(octet, 15), 1n, 128, 191} : Utf8.Lead}
  {==}

def Laws.lead_ed(octet, e1, e2, e3, e4, e5, e6):
  %e1 : {Utf8.lead.ascii(octet, _) == Utf8.Opens{13, 1n, 128, 159} : Utf8.Lead}
  %e2 : {Utf8.lead.low(octet, _) == Utf8.Opens{13, 1n, 128, 159} : Utf8.Lead}
  %e3 : {Utf8.lead.two(octet, _) == Utf8.Opens{13, 1n, 128, 159} : Utf8.Lead}
  %e4 : {Utf8.lead.e0(octet, _) == Utf8.Opens{13, 1n, 128, 159} : Utf8.Lead}
  %e5 : {Utf8.lead.e1(octet, _) == Utf8.Opens{13, 1n, 128, 159} : Utf8.Lead}
  %e6 : {Utf8.lead.ed(octet, _) == Utf8.Opens{13, 1n, 128, 159} : Utf8.Lead}
  {==}

def Laws.lead_ee(octet, e1, e2, e3, e4, e5, e6, e7):
  %e1 : {Utf8.lead.ascii(octet, _) == Utf8.Opens{U32.and(octet, 15), 1n, 128, 191} : Utf8.Lead}
  %e2 : {Utf8.lead.low(octet, _) == Utf8.Opens{U32.and(octet, 15), 1n, 128, 191} : Utf8.Lead}
  %e3 : {Utf8.lead.two(octet, _) == Utf8.Opens{U32.and(octet, 15), 1n, 128, 191} : Utf8.Lead}
  %e4 : {Utf8.lead.e0(octet, _) == Utf8.Opens{U32.and(octet, 15), 1n, 128, 191} : Utf8.Lead}
  %e5 : {Utf8.lead.e1(octet, _) == Utf8.Opens{U32.and(octet, 15), 1n, 128, 191} : Utf8.Lead}
  %e6 : {Utf8.lead.ed(octet, _) == Utf8.Opens{U32.and(octet, 15), 1n, 128, 191} : Utf8.Lead}
  %e7 : {Utf8.lead.ee(octet, _) == Utf8.Opens{U32.and(octet, 15), 1n, 128, 191} : Utf8.Lead}
  {==}

def Laws.lead_f0(octet, e1, e2, e3, e4, e5, e6, e7, e8):
  %e1 : {Utf8.lead.ascii(octet, _) == Utf8.Opens{0, 2n, 144, 191} : Utf8.Lead}
  %e2 : {Utf8.lead.low(octet, _) == Utf8.Opens{0, 2n, 144, 191} : Utf8.Lead}
  %e3 : {Utf8.lead.two(octet, _) == Utf8.Opens{0, 2n, 144, 191} : Utf8.Lead}
  %e4 : {Utf8.lead.e0(octet, _) == Utf8.Opens{0, 2n, 144, 191} : Utf8.Lead}
  %e5 : {Utf8.lead.e1(octet, _) == Utf8.Opens{0, 2n, 144, 191} : Utf8.Lead}
  %e6 : {Utf8.lead.ed(octet, _) == Utf8.Opens{0, 2n, 144, 191} : Utf8.Lead}
  %e7 : {Utf8.lead.ee(octet, _) == Utf8.Opens{0, 2n, 144, 191} : Utf8.Lead}
  %e8 : {Utf8.lead.f0(octet, _) == Utf8.Opens{0, 2n, 144, 191} : Utf8.Lead}
  {==}

def Laws.lead_f1(octet, e1, e2, e3, e4, e5, e6, e7, e8, e9):
  %e1 : {Utf8.lead.ascii(octet, _) == Utf8.Opens{U32.and(octet, 7), 2n, 128, 191} : Utf8.Lead}
  %e2 : {Utf8.lead.low(octet, _) == Utf8.Opens{U32.and(octet, 7), 2n, 128, 191} : Utf8.Lead}
  %e3 : {Utf8.lead.two(octet, _) == Utf8.Opens{U32.and(octet, 7), 2n, 128, 191} : Utf8.Lead}
  %e4 : {Utf8.lead.e0(octet, _) == Utf8.Opens{U32.and(octet, 7), 2n, 128, 191} : Utf8.Lead}
  %e5 : {Utf8.lead.e1(octet, _) == Utf8.Opens{U32.and(octet, 7), 2n, 128, 191} : Utf8.Lead}
  %e6 : {Utf8.lead.ed(octet, _) == Utf8.Opens{U32.and(octet, 7), 2n, 128, 191} : Utf8.Lead}
  %e7 : {Utf8.lead.ee(octet, _) == Utf8.Opens{U32.and(octet, 7), 2n, 128, 191} : Utf8.Lead}
  %e8 : {Utf8.lead.f0(octet, _) == Utf8.Opens{U32.and(octet, 7), 2n, 128, 191} : Utf8.Lead}
  %e9 : {Utf8.lead.f1(octet, _) == Utf8.Opens{U32.and(octet, 7), 2n, 128, 191} : Utf8.Lead}
  {==}

def Laws.lead_f4(octet, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10):
  %e1 : {Utf8.lead.ascii(octet, _) == Utf8.Opens{4, 2n, 128, 143} : Utf8.Lead}
  %e2 : {Utf8.lead.low(octet, _) == Utf8.Opens{4, 2n, 128, 143} : Utf8.Lead}
  %e3 : {Utf8.lead.two(octet, _) == Utf8.Opens{4, 2n, 128, 143} : Utf8.Lead}
  %e4 : {Utf8.lead.e0(octet, _) == Utf8.Opens{4, 2n, 128, 143} : Utf8.Lead}
  %e5 : {Utf8.lead.e1(octet, _) == Utf8.Opens{4, 2n, 128, 143} : Utf8.Lead}
  %e6 : {Utf8.lead.ed(octet, _) == Utf8.Opens{4, 2n, 128, 143} : Utf8.Lead}
  %e7 : {Utf8.lead.ee(octet, _) == Utf8.Opens{4, 2n, 128, 143} : Utf8.Lead}
  %e8 : {Utf8.lead.f0(octet, _) == Utf8.Opens{4, 2n, 128, 143} : Utf8.Lead}
  %e9 : {Utf8.lead.f1(octet, _) == Utf8.Opens{4, 2n, 128, 143} : Utf8.Lead}
  %e10 : {Utf8.lead.f4(_) == Utf8.Opens{4, 2n, 128, 143} : Utf8.Lead}
  {==}

def Laws.lead_high(octet, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10):
  %e1 : {Utf8.lead.ascii(octet, _) == Utf8.Stray{} : Utf8.Lead}
  %e2 : {Utf8.lead.low(octet, _) == Utf8.Stray{} : Utf8.Lead}
  %e3 : {Utf8.lead.two(octet, _) == Utf8.Stray{} : Utf8.Lead}
  %e4 : {Utf8.lead.e0(octet, _) == Utf8.Stray{} : Utf8.Lead}
  %e5 : {Utf8.lead.e1(octet, _) == Utf8.Stray{} : Utf8.Lead}
  %e6 : {Utf8.lead.ed(octet, _) == Utf8.Stray{} : Utf8.Lead}
  %e7 : {Utf8.lead.ee(octet, _) == Utf8.Stray{} : Utf8.Lead}
  %e8 : {Utf8.lead.f0(octet, _) == Utf8.Stray{} : Utf8.Lead}
  %e9 : {Utf8.lead.f1(octet, _) == Utf8.Stray{} : Utf8.Lead}
  %e10 : {Utf8.lead.f4(_) == Utf8.Stray{} : Utf8.Lead}
  {==}
