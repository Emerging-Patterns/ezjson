# proofs of laws/JsDropsSignOfZero.bend
import Base
import ../src/fixed.bend as F
import ../src/js.bend as J
import ../laws/JsDropsSignOfZero.bend as Laws

def Laws.write_zero(neg, _up, _down):
  {==}

def Laws.write_plain(_ch, _tl, _up, _down):
  {==}

def Laws.write_minus(_ch, _tl, _up, _down):
  {==}

def Laws.js_text_minus(_txt):
  {==}

def Laws.js_text_plain(ch, tl, h):
  %Equal.sym(Bool, Char.is_eq(ch, '-'), False{}, h)
    : {J.text.at(_, ch, tl) == J.parted(F.parts(SCon{ch, tl}), False{})
      : Maybe<&2, String>}
  {==}
