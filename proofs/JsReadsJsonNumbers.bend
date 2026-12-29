# proofs of laws/JsReadsJsonNumbers.bend
import Base
import ../src/value.bend as V
import ../src/js.bend as J
import ../laws/JsReadsJsonNumbers.bend as Laws

def Laws.js_none(txt, h):
  %Equal.sym(Bool, V.num.ok(txt), False{}, h)
    : {J.js.go(_, txt) == None{} : Maybe<&2, String>}
  {==}

def Laws.js_some(txt, h):
  %Equal.sym(Bool, V.num.ok(txt), True{}, h)
    : {J.js.go(_, txt) == J.text(txt) : Maybe<&2, String>}
  {==}

def Laws.exponent_empty(_int, _frac, _neg, _minus):
  {==}

def Laws.exponent_fits(int, frac, neg, ch, tl, minus, kk, h):
  %Equal.sym(Maybe<&2, U32>, U32.read(SCon{ch, tl}), Some{kk}, h)
    : {J.placed(_, minus, int, frac, neg)
      == Some{J.write(J.sig(int, frac, neg, U32.to_nat(kk)), minus)}
      : Maybe<&2, String>}
  {==}

def Laws.exponent_past(int, frac, neg, ch, tl, minus, h):
  %Equal.sym(Maybe<&2, U32>, U32.read(SCon{ch, tl}), None{}, h)
    : {J.placed(_, minus, int, frac, neg) == None{} : Maybe<&2, String>}
  {==}
