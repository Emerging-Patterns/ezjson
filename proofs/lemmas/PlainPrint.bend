# print and pretty written as plain appends, one case a shape, which is what
# the proofs read; and that src/print.bend's walks, which build a text
# backwards in one loop, give the same text
import Base
import ../../src/value.bend as V
import ../../src/print.bend as Print
import ../../main.bend as Ezjson
import ../../laws/defs/CursorAndNumberRules.bend as D1
import ./PutIsEscape.bend as Put
import ./DeepPrint.bend as Deep

# the chars of a string with quotes, backslashes, and controls escaped
def escape(cs: List<&2, Char>) -> String:
  match cs:
    case Nil{}:
      ""
    case Con{c, t}:
      Print.escape.char(c) ++ escape(t)

# a string in quotes, escaped
def quote(txt: String) -> String:
  "\"" ++ escape(String.to_list(txt)) ++ "\""

# a value as compact JSON
def print(val: V.Json) -> String:
  match val:
    case V.JNull{}:
      "null"
    case V.JBool{True{}}:
      "true"
    case V.JBool{False{}}:
      "false"
    case V.JNum{raw}:
      raw
    case V.JStr{s}:
      quote(s)
    case V.JSpan{src, +n}:
      quote(V.span.str(src, n, U32.is_zero(n)))
    case V.JArr{items}:
      "[" ++ print(items) ++ "]"
    case V.JObj{pairs}:
      "{" ++ print(pairs) ++ "}"
    case V.JNil{}:
      ""
    case V.JCons{h, V.JNil{}}:
      print(h)
    case V.JCons{h, t}:
      print(h) ++ "," ++ print(t)
    case V.JPair{k, v, V.JNil{}}:
      quote(k) ++ ":" ++ print(v)
    case V.JPair{k, v, r}:
      quote(k) ++ ":" ++ print(v) ++ "," ++ print(r)
    case V.JBind{src, +n, v, V.JNil{}}:
      quote(V.span.str(src, n, U32.is_zero(n))) ++ ":" ++ print(v)
    case V.JBind{src, +n, v, r}:
      quote(V.span.str(src, n, U32.is_zero(n))) ++ ":" ++ print(v) ++ "," ++ print(r)

# a value as indented JSON. `pad` is the spaces a value's lines start with,
# after their newline. For a chain of cells, a newline and `pad` start each
# element or member, and `close` follows the last one, before the bracket
def pretty.go(val: V.Json, +pad: String, +close: String) -> String:
  match val:
    case V.JNull{}:
      "null"
    case V.JBool{True{}}:
      "true"
    case V.JBool{False{}}:
      "false"
    case V.JNum{raw}:
      raw
    case V.JStr{s}:
      quote(s)
    case V.JSpan{src, +n}:
      quote(V.span.str(src, n, U32.is_zero(n)))
    case V.JArr{V.JNil{}}:
      "[]"
    case V.JArr{items}:
      +inner = "  " ++ pad
      "[\n" ++ inner ++ pretty.go(items, inner, "\n" ++ pad) ++ "]"
    case V.JObj{V.JNil{}}:
      "{}"
    case V.JObj{pairs}:
      +inner = "  " ++ pad
      "{\n" ++ inner ++ pretty.go(pairs, inner, "\n" ++ pad) ++ "}"
    case V.JNil{}:
      ""
    case V.JCons{h, V.JNil{}}:
      pretty.go(h, pad, "") ++ close
    case V.JCons{h, t}:
      pretty.go(h, pad, "") ++ ",\n" ++ pad ++ pretty.go(t, pad, close)
    case V.JPair{k, v, V.JNil{}}:
      quote(k) ++ ": " ++ pretty.go(v, pad, "") ++ close
    case V.JPair{k, v, r}:
      quote(k) ++ ": " ++ pretty.go(v, pad, "") ++ ",\n" ++ pad ++ pretty.go(r, pad, close)
    case V.JBind{src, +n, v, V.JNil{}}:
      quote(V.span.str(src, n, U32.is_zero(n))) ++ ": " ++ pretty.go(v, pad, "") ++ close
    case V.JBind{src, +n, v, r}:
      quote(V.span.str(src, n, U32.is_zero(n))) ++ ": " ++ pretty.go(v, pad, "") ++ ",\n" ++ pad ++
        pretty.go(r, pad, close)

# a value as JSON indented two spaces a level, one element or member a line
def pretty(val: V.Json) -> String:
  pretty.go(val, "", "")

# --- turning a text around ---

# a text turned around onto `out`, with a second text after the first
law rev_app:
  for +aa: String
  for +bb: String
  for +out: String
  {String.reverse.go(aa ++ bb, out) == String.reverse.go(bb, String.reverse.go(aa, out)) : String}

def rev_app(aa, bb, out):
  match aa:
    case SNil{}:
      {==}
    case SCon{ch, tl}:
      rev_app(tl, bb, SCon{ch, out})

# a text turned around onto `out` and back onto `end`
law rev_rev:
  for +aa: String
  for +out: String
  for +end: String
  {String.reverse.go(String.reverse.go(aa, out), end) == String.reverse.go(out, aa ++ end) : String}

def rev_rev(aa, out, end):
  match aa:
    case SNil{}:
      {==}
    case SCon{ch, tl}:
      rev_rev(tl, SCon{ch, out}, end)

# a text and nothing after it
law app_nil:
  for +aa: String
  {aa ++ "" == aa : String}

def app_nil(aa):
  match aa:
    case SNil{}:
      {==}
    case SCon{ch, tl}:
      Equal.cong(String, String, zz => SCon{ch, zz}, tl ++ "", tl, app_nil(tl))

# a text equal to a short one is short
law as_short:
  for -aa: String
  for -bb: String
  for ee: {aa == bb : String}
  for hh: {D1.short(aa) == True{} : Bool}
  {D1.short(bb) == True{} : Bool}

def as_short(aa, bb, ee, hh):
  Equal.trans(Bool, D1.short(bb), D1.short(aa), True{}, Equal.sym(Bool, D1.short(aa), D1.short(bb), Equal.cong(String,
    Bool, zz => D1.short(zz), aa, bb, ee)), hh)

# a text built backwards from nothing is the text once it is turned around
law turned:
  for +back: String
  for +txt: String
  for h_b: {back == String.reverse.go(txt, "") : String}
  {String.reverse.go(back, "") == txt : String}

def turned(back, txt, h_b):
  Equal.trans(String, String.reverse.go(back, ""), String.reverse.go(String.reverse.go(txt, ""), ""), txt,
    Equal.cong(String, String, zz => String.reverse.go(zz, ""), back, String.reverse.go(txt, ""), h_b),
    Equal.trans(String, String.reverse.go(String.reverse.go(txt, ""), ""), txt ++ "", txt, rev_rev(txt, "", ""),
      app_nil(txt)))

# --- spans ---

# span.onto puts span.str's chars onto `out`, backwards
law span_onto:
  for +src: String
  for +nn: U32
  for zz: Bool
  for +out: String
  {V.span.onto(src, nn, zz, out) == String.reverse.go(V.span.str(src, nn, zz), out) : String}

def span_onto(src, nn, zz, out):
  match src zz:
    case ss True{}:
      {==}
    case SNil{} False{}:
      {==}
    case SCon{ch, tl} False{}:
      span_onto(tl, U32.sub(nn, 1), U32.is_zero(U32.sub(nn, 1)), SCon{ch, out})

# span.text is span.str
law span_text:
  for +src: String
  for +nn: U32
  {V.span.text(src, nn) == V.span.str(src, nn, U32.is_zero(nn)) : String}

def span_text(src, nn):
  turned(V.span.onto(src, nn, U32.is_zero(nn), ""), V.span.str(src, nn, U32.is_zero(nn)),
    span_onto(src, nn, U32.is_zero(nn), ""))

# --- strings ---

# escape.onto puts the escaped chars onto `out`, backwards
law esc_onto:
  for +txt: String
  for +out: String
  {Print.escape.onto(txt, out) == String.reverse.go(escape(String.to_list(txt)), out) : String}

def esc_onto(txt, out):
  match txt:
    case SNil{}:
      {==}
    case SCon{+ch, +tl}:
      +now = String.reverse.go(Print.escape.char(ch), out)
      %Equal.sym(String, Print.escape.put(ch, out), now, Put.put_is(ch, out)) :
        {Print.escape.onto(tl, _) == String.reverse.go(Print.escape.char(ch) ++ escape(String.to_list(tl)), out) :
          String}
      Equal.trans(String, Print.escape.onto(tl, now), String.reverse.go(escape(String.to_list(tl)), now),
        String.reverse.go(Print.escape.char(ch) ++ escape(String.to_list(tl)), out), esc_onto(tl, now),
        Equal.sym(String, String.reverse.go(Print.escape.char(ch) ++ escape(String.to_list(tl)), out),
          String.reverse.go(escape(String.to_list(tl)), now), rev_app(Print.escape.char(ch),
            escape(String.to_list(tl)), out)))

# escape.span reads a span as escape.onto reads its chars
law esc_span:
  for +src: String
  for +nn: U32
  for zz: Bool
  for +out: String
  {Print.escape.span(src, nn, zz, out) == Print.escape.onto(V.span.str(src, nn, zz), out) : String}

def esc_span(src, nn, zz, out):
  match src zz:
    case ss True{}:
      {==}
    case SNil{} False{}:
      {==}
    case SCon{+ch, tl} False{}:
      esc_span(tl, U32.sub(nn, 1), U32.is_zero(U32.sub(nn, 1)), Print.escape.put(ch, out))

# quote.onto puts the quoted text onto `out`, backwards
law quote_onto:
  for +txt: String
  for +out: String
  {Print.quote.onto(txt, out) == String.reverse.go(quote(txt), out) : String}

def quote_onto(txt, out):
  +esc = {escape(String.to_list(txt)) : String}
  Equal.trans(String, Print.quote.onto(txt, out), SCon{'"', String.reverse.go(esc, SCon{'"', out})},
    String.reverse.go(quote(txt), out),
    Equal.cong(String, String, zz => SCon{'"', zz}, Print.escape.onto(txt, SCon{'"', out}), String.reverse.go(esc,
      SCon{'"', out}), esc_onto(txt, SCon{'"', out})),
    Equal.sym(String, String.reverse.go(esc ++ "\"", SCon{'"', out}), SCon{'"', String.reverse.go(esc, SCon{'"', out})},
      rev_app(esc, "\"", SCon{'"', out})))

# quote.span puts the quoted span onto `out`, backwards
law quote_span:
  for +src: String
  for +nn: U32
  for +out: String
  {Print.quote.span(src, nn, out) == String.reverse.go(quote(V.span.str(src, nn, U32.is_zero(nn))), out) : String}

def quote_span(src, nn, out):
  +txt = {V.span.str(src, nn, U32.is_zero(nn)) : String}
  Equal.trans(String, Print.quote.span(src, nn, out), Print.quote.onto(txt, out), String.reverse.go(quote(txt), out),
    Equal.cong(String, String, zz => SCon{'"', zz}, Print.escape.span(src, nn, U32.is_zero(nn), SCon{'"', out}),
      Print.escape.onto(txt, SCon{'"', out}), esc_span(src, nn, U32.is_zero(nn), SCon{'"', out})),
    quote_onto(txt, out))

# --- compact text ---

# a cell and the chain after it: the first text, `ch`, and the rest
law then:
  for +one: String
  for +ch: Char
  for +two: String
  for +out: String
  {String.reverse.go(two, SCon{ch, String.reverse.go(one, out)}) == String.reverse.go(one ++ SCon{ch, two}, out) :
    String}

def then(one, ch, two, out):
  Equal.sym(String, String.reverse.go(one ++ SCon{ch, two}, out), String.reverse.go(two, SCon{ch,
    String.reverse.go(one, out)}), rev_app(one, SCon{ch, two}, out))

# an element that is not the last
law cons_onto.go:
  for +hd: V.Json
  for +tl: V.Json
  for +out: String
  for +ih_h: {Print.print.onto(hd, out) == String.reverse.go(print(hd), out) : String}
  for +ih_t: {Print.print.onto(tl, SCon{',', String.reverse.go(print(hd), out)})
    == String.reverse.go(print(tl), SCon{',', String.reverse.go(print(hd), out)}) : String}
  {Print.print.onto(tl, SCon{',', Print.print.onto(hd, out)}) == String.reverse.go(print(hd) ++ "," ++ print(tl), out) :
    String}

def cons_onto.go(hd, tl, out, ih_h, ih_t):
  +was = {String.reverse.go(print(hd), out) : String}
  Equal.trans(String, Print.print.onto(tl, SCon{',', Print.print.onto(hd, out)}), Print.print.onto(tl, SCon{',', was}),
    String.reverse.go(print(hd) ++ "," ++ print(tl), out),
    Equal.cong(String, String, zz => Print.print.onto(tl, SCon{',', zz}), Print.print.onto(hd, out), was, ih_h),
    Equal.trans(String, Print.print.onto(tl, SCon{',', was}), String.reverse.go(print(tl), SCon{',', was}),
      String.reverse.go(print(hd) ++ "," ++ print(tl), out), ih_t, then(print(hd), ',', print(tl), out)))

# a chain of elements
law cons_onto:
  for +hd: V.Json
  for +tl: V.Json
  for +out: String
  for +ih_h: {Print.print.onto(hd, out) == String.reverse.go(print(hd), out) : String}
  for +ih_t: {Print.print.onto(tl, SCon{',', String.reverse.go(print(hd), out)})
    == String.reverse.go(print(tl), SCon{',', String.reverse.go(print(hd), out)}) : String}
  {Print.print.onto(V.JCons{hd, tl}, out) == String.reverse.go(print(V.JCons{hd, tl}), out) : String}

def cons_onto(hd, tl, out, ih_h, ih_t):
  match tl:
    case V.JNil{}:
      ih_h
    case V.JNull{}:
      cons_onto.go(hd, V.JNull{}, out, ih_h, ih_t)
    case V.JBool{b0}:
      cons_onto.go(hd, V.JBool{b0}, out, ih_h, ih_t)
    case V.JNum{r0}:
      cons_onto.go(hd, V.JNum{r0}, out, ih_h, ih_t)
    case V.JStr{s0}:
      cons_onto.go(hd, V.JStr{s0}, out, ih_h, ih_t)
    case V.JArr{+c0}:
      cons_onto.go(hd, V.JArr{c0}, out, ih_h, ih_t)
    case V.JObj{+p0}:
      cons_onto.go(hd, V.JObj{p0}, out, ih_h, ih_t)
    case V.JCons{+h0, +t0}:
      cons_onto.go(hd, V.JCons{h0, t0}, out, ih_h, ih_t)
    case V.JPair{+k0, +v0, +r0}:
      cons_onto.go(hd, V.JPair{k0, v0, r0}, out, ih_h, ih_t)
    case V.JSpan{+s0, +n0}:
      cons_onto.go(hd, V.JSpan{s0, n0}, out, ih_h, ih_t)
    case V.JBind{+s0, +n0, +v0, +r0}:
      cons_onto.go(hd, V.JBind{s0, n0, v0, r0}, out, ih_h, ih_t)

# a member: its key's text `key`, a colon and its value. `qq` is the key's text
# as the walk put it onto `out`
law member_onto:
  for +qq: String
  for +key: String
  for +vv: V.Json
  for +out: String
  for +hq: {qq == String.reverse.go(key, out) : String}
  for +ih_v: {Print.print.onto(vv, SCon{':', String.reverse.go(key, out)})
    == String.reverse.go(print(vv), SCon{':', String.reverse.go(key, out)}) : String}
  {Print.print.onto(vv, SCon{':', qq}) == String.reverse.go(key ++ ":" ++ print(vv), out) : String}

def member_onto(qq, key, vv, out, hq, ih_v):
  +was = {String.reverse.go(key, out) : String}
  Equal.trans(String, Print.print.onto(vv, SCon{':', qq}), Print.print.onto(vv, SCon{':', was}),
    String.reverse.go(key ++ ":" ++ print(vv), out),
    Equal.cong(String, String, zz => Print.print.onto(vv, SCon{':', zz}), qq, was, hq),
    Equal.trans(String, Print.print.onto(vv, SCon{':', was}), String.reverse.go(print(vv), SCon{':', was}),
      String.reverse.go(key ++ ":" ++ print(vv), out), ih_v, then(key, ':', print(vv), out)))

# a key, a char and a text, with one more text after them
law app3:
  for +aa: String
  for +ch: Char
  for +bb: String
  for +cc: String
  {(aa ++ SCon{ch, bb}) ++ cc == aa ++ SCon{ch, bb ++ cc} : String}

def app3(aa, ch, bb, cc):
  match aa:
    case SNil{}:
      {==}
    case SCon{hd, tl}:
      Equal.cong(String, String, zz => SCon{hd, zz}, (tl ++ SCon{ch, bb}) ++ cc, tl ++ SCon{ch, bb ++ cc}, app3(tl, ch,
        bb, cc))

# a member that is not the last
law pair_onto.go:
  for +qq: String
  for +key: String
  for +vv: V.Json
  for +rr: V.Json
  for +out: String
  for +hq: {qq == String.reverse.go(key, out) : String}
  for +ih_v: {Print.print.onto(vv, SCon{':', String.reverse.go(key, out)})
    == String.reverse.go(print(vv), SCon{':', String.reverse.go(key, out)}) : String}
  for +ih_r: {Print.print.onto(rr, SCon{',', String.reverse.go(key ++ ":" ++ print(vv), out)})
    == String.reverse.go(print(rr), SCon{',', String.reverse.go(key ++ ":" ++ print(vv), out)}) : String}
  {Print.print.onto(rr, SCon{',', Print.print.onto(vv, SCon{':', qq})})
    == String.reverse.go(key ++ ":" ++ print(vv) ++ "," ++ print(rr), out) : String}

def pair_onto.go(qq, key, vv, rr, out, hq, ih_v, ih_r):
  +mem = {key ++ ":" ++ print(vv) : String}
  +was = {String.reverse.go(mem, out) : String}
  Equal.trans(String, Print.print.onto(rr, SCon{',', Print.print.onto(vv, SCon{':', qq})}), Print.print.onto(rr,
    SCon{',', was}), String.reverse.go(key ++ ":" ++ print(vv) ++ "," ++ print(rr), out),
    Equal.cong(String, String, zz => Print.print.onto(rr, SCon{',', zz}), Print.print.onto(vv, SCon{':', qq}), was,
      member_onto(qq, key, vv, out, hq, ih_v)),
    Equal.trans(String, Print.print.onto(rr, SCon{',', was}), String.reverse.go(print(rr), SCon{',', was}),
      String.reverse.go(key ++ ":" ++ print(vv) ++ "," ++ print(rr), out), ih_r,
      Equal.trans(String, String.reverse.go(print(rr), SCon{',', was}), String.reverse.go(mem ++ "," ++ print(rr), out),
        String.reverse.go(key ++ ":" ++ print(vv) ++ "," ++ print(rr), out), then(mem, ',', print(rr), out),
        Equal.cong(String, String, zz => String.reverse.go(zz, out), mem ++ "," ++ print(rr),
          key ++ ":" ++ print(vv) ++ "," ++ print(rr), app3(key, ':', print(vv), "," ++ print(rr))))))

# a chain of members, the first one with its own key
law pair_onto:
  for +kk: String
  for +vv: V.Json
  for +rr: V.Json
  for +out: String
  for +ih_v: {Print.print.onto(vv, SCon{':', String.reverse.go(quote(kk), out)})
    == String.reverse.go(print(vv), SCon{':', String.reverse.go(quote(kk), out)}) : String}
  for +ih_r: {Print.print.onto(rr, SCon{',', String.reverse.go(quote(kk) ++ ":" ++ print(vv), out)})
    == String.reverse.go(print(rr), SCon{',', String.reverse.go(quote(kk) ++ ":" ++ print(vv), out)}) :
      String}
  {Print.print.onto(V.JPair{kk, vv, rr}, out) == String.reverse.go(print(V.JPair{kk, vv, rr}), out) : String}

def pair_onto(kk, vv, rr, out, ih_v, ih_r):
  match rr:
    case V.JNil{}:
      member_onto(Print.quote.onto(kk, out), quote(kk), vv, out, quote_onto(kk, out), ih_v)
    case V.JNull{}:
      pair_onto.go(Print.quote.onto(kk, out), quote(kk), vv, V.JNull{}, out, quote_onto(kk, out), ih_v, ih_r)
    case V.JBool{b0}:
      pair_onto.go(Print.quote.onto(kk, out), quote(kk), vv, V.JBool{b0}, out, quote_onto(kk, out), ih_v, ih_r)
    case V.JNum{r0}:
      pair_onto.go(Print.quote.onto(kk, out), quote(kk), vv, V.JNum{r0}, out, quote_onto(kk, out), ih_v, ih_r)
    case V.JStr{s0}:
      pair_onto.go(Print.quote.onto(kk, out), quote(kk), vv, V.JStr{s0}, out, quote_onto(kk, out), ih_v, ih_r)
    case V.JArr{+c0}:
      pair_onto.go(Print.quote.onto(kk, out), quote(kk), vv, V.JArr{c0}, out, quote_onto(kk, out), ih_v, ih_r)
    case V.JObj{+p0}:
      pair_onto.go(Print.quote.onto(kk, out), quote(kk), vv, V.JObj{p0}, out, quote_onto(kk, out), ih_v, ih_r)
    case V.JCons{+h0, +t0}:
      pair_onto.go(Print.quote.onto(kk, out), quote(kk), vv, V.JCons{h0, t0}, out, quote_onto(kk, out), ih_v, ih_r)
    case V.JPair{+k0, +v0, +r0}:
      pair_onto.go(Print.quote.onto(kk, out), quote(kk), vv, V.JPair{k0, v0, r0}, out, quote_onto(kk, out), ih_v, ih_r)
    case V.JSpan{+s0, +n0}:
      pair_onto.go(Print.quote.onto(kk, out), quote(kk), vv, V.JSpan{s0, n0}, out, quote_onto(kk, out), ih_v, ih_r)
    case V.JBind{+s0, +n0, +v0, +r0}:
      pair_onto.go(Print.quote.onto(kk, out), quote(kk), vv, V.JBind{s0, n0, v0, r0}, out, quote_onto(kk, out), ih_v,
        ih_r)

# a chain of members, the first one keyed by a span
law bind_onto:
  for +src: String
  for +nn: U32
  for +vv: V.Json
  for +rr: V.Json
  for +out: String
  for +ih_v: {Print.print.onto(vv, SCon{':', String.reverse.go(quote(V.span.str(src, nn, U32.is_zero(nn))), out)})
    == String.reverse.go(print(vv), SCon{':', String.reverse.go(quote(V.span.str(src, nn, U32.is_zero(nn))),
      out)}) : String}
  for +ih_r: {Print.print.onto(rr, SCon{',', String.reverse.go(quote(V.span.str(src, nn,
    U32.is_zero(nn))) ++ ":" ++ print(vv), out)})
    == String.reverse.go(print(rr), SCon{',', String.reverse.go(quote(V.span.str(src, nn,
      U32.is_zero(nn))) ++ ":" ++ print(vv), out)}) :
      String}
  {Print.print.onto(V.JBind{src, nn, vv, rr}, out) == String.reverse.go(print(V.JBind{src, nn, vv, rr}), out) : String}

def bind_onto(src, nn, vv, rr, out, ih_v, ih_r):
  match rr:
    case V.JNil{}:
      member_onto(Print.quote.span(src, nn, out), quote(V.span.str(src, nn, U32.is_zero(nn))), vv, out, quote_span(src,
        nn, out), ih_v)
    case V.JNull{}:
      pair_onto.go(Print.quote.span(src, nn, out), quote(V.span.str(src, nn, U32.is_zero(nn))), vv, V.JNull{}, out,
        quote_span(src, nn, out), ih_v, ih_r)
    case V.JBool{b0}:
      pair_onto.go(Print.quote.span(src, nn, out), quote(V.span.str(src, nn, U32.is_zero(nn))), vv, V.JBool{b0}, out,
        quote_span(src, nn, out), ih_v, ih_r)
    case V.JNum{r0}:
      pair_onto.go(Print.quote.span(src, nn, out), quote(V.span.str(src, nn, U32.is_zero(nn))), vv, V.JNum{r0}, out,
        quote_span(src, nn, out), ih_v, ih_r)
    case V.JStr{s0}:
      pair_onto.go(Print.quote.span(src, nn, out), quote(V.span.str(src, nn, U32.is_zero(nn))), vv, V.JStr{s0}, out,
        quote_span(src, nn, out), ih_v, ih_r)
    case V.JArr{+c0}:
      pair_onto.go(Print.quote.span(src, nn, out), quote(V.span.str(src, nn, U32.is_zero(nn))), vv, V.JArr{c0}, out,
        quote_span(src, nn, out), ih_v, ih_r)
    case V.JObj{+p0}:
      pair_onto.go(Print.quote.span(src, nn, out), quote(V.span.str(src, nn, U32.is_zero(nn))), vv, V.JObj{p0}, out,
        quote_span(src, nn, out), ih_v, ih_r)
    case V.JCons{+h0, +t0}:
      pair_onto.go(Print.quote.span(src, nn, out), quote(V.span.str(src, nn, U32.is_zero(nn))), vv, V.JCons{h0, t0},
        out, quote_span(src, nn, out), ih_v, ih_r)
    case V.JPair{+k0, +v0, +r0}:
      pair_onto.go(Print.quote.span(src, nn, out), quote(V.span.str(src, nn, U32.is_zero(nn))), vv, V.JPair{k0, v0,
        r0}, out, quote_span(src, nn, out), ih_v, ih_r)
    case V.JSpan{+s0, +n0}:
      pair_onto.go(Print.quote.span(src, nn, out), quote(V.span.str(src, nn, U32.is_zero(nn))), vv, V.JSpan{s0, n0},
        out, quote_span(src, nn, out), ih_v, ih_r)
    case V.JBind{+s0, +n0, +v0, +r0}:
      pair_onto.go(Print.quote.span(src, nn, out), quote(V.span.str(src, nn, U32.is_zero(nn))), vv, V.JBind{s0, n0, v0,
        r0}, out, quote_span(src, nn, out), ih_v, ih_r)

# print.onto puts a value's text onto `out`, backwards
law print_onto:
  for +val: V.Json
  for +out: String
  {Print.print.onto(val, out) == String.reverse.go(print(val), out) : String}

def print_onto(val, out):
  match val:
    case V.JNull{}:
      {==}
    case V.JBool{True{}}:
      {==}
    case V.JBool{False{}}:
      {==}
    case V.JNum{raw}:
      {==}
    case V.JStr{txt}:
      quote_onto(txt, out)
    case V.JSpan{src, nn}:
      quote_span(src, nn, out)
    case V.JArr{+cc}:
      Equal.trans(String, SCon{']', Print.print.onto(cc, SCon{'[', out})}, SCon{']', String.reverse.go(print(cc),
        SCon{'[', out})}, String.reverse.go(print(V.JArr{cc}), out),
        Equal.cong(String, String, zz => SCon{']', zz}, Print.print.onto(cc, SCon{'[', out}),
          String.reverse.go(print(cc), SCon{'[', out}), print_onto(cc, SCon{'[', out})),
        Equal.sym(String, String.reverse.go(print(cc) ++ "]", SCon{'[', out}), SCon{']', String.reverse.go(print(cc),
          SCon{'[', out})}, rev_app(print(cc), "]", SCon{'[', out})))
    case V.JObj{+cc}:
      Equal.trans(String, SCon{'}', Print.print.onto(cc, SCon{'{', out})}, SCon{'}', String.reverse.go(print(cc),
        SCon{'{', out})}, String.reverse.go(print(V.JObj{cc}), out),
        Equal.cong(String, String, zz => SCon{'}', zz}, Print.print.onto(cc, SCon{'{', out}),
          String.reverse.go(print(cc), SCon{'{', out}), print_onto(cc, SCon{'{', out})),
        Equal.sym(String, String.reverse.go(print(cc) ++ "}", SCon{'{', out}), SCon{'}', String.reverse.go(print(cc),
          SCon{'{', out})}, rev_app(print(cc), "}", SCon{'{', out})))
    case V.JNil{}:
      {==}
    case V.JCons{+hd, +tl}:
      cons_onto(hd, tl, out, print_onto(hd, out), print_onto(tl, SCon{',', String.reverse.go(print(hd), out)}))
    case V.JPair{+kk, +vv, +rr}:
      pair_onto(kk, vv, rr, out, print_onto(vv, SCon{':', String.reverse.go(quote(kk), out)}),
        print_onto(rr, SCon{',', String.reverse.go(quote(kk) ++ ":" ++ print(vv), out)}))
    case V.JBind{+src, +nn, +vv, +rr}:
      +key = {quote(V.span.str(src, nn, U32.is_zero(nn))) : String}
      bind_onto(src, nn, vv, rr, out, print_onto(vv, SCon{':', String.reverse.go(key, out)}),
        print_onto(rr, SCon{',', String.reverse.go(key ++ ":" ++ print(vv), out)}))

# the text print writes is the plain one
law print_plain:
  for +val: V.Json
  {Ezjson.print(val) == print(val) : String}

def print_plain(val):
  Equal.trans(String, Ezjson.print(val), String.reverse.go(Print.print.onto(val, ""), ""), print(val),
    Equal.cong(String, String, x => String.reverse.go(x, ""),
      Print.print.down(Print.print.fuel(val), 1000n, val, ""), Print.print.onto(val, ""),
      Deep.down_same(Print.print.fuel(val), 1000n, val, "")),
    turned(Print.print.onto(val, ""), print(val), print_onto(val, "")))

# --- indented text ---

# a text, then a comma, a newline, `pad` and a second text
law next_then:
  for +one: String
  for +pad: String
  for +two: String
  for +out: String
  {String.reverse.go(two, Print.pretty.next(pad, String.reverse.go(one, out)))
    == String.reverse.go(one ++ ",\n" ++ pad ++ two, out) : String}

def next_then(one, pad, two, out):
  +was = {String.reverse.go(one, out) : String}
  +mid = {SCon{'\n', SCon{',', was}} : String}
  Equal.trans(String, String.reverse.go(two, String.reverse.go(pad, mid)), String.reverse.go(pad ++ two, mid),
    String.reverse.go(one ++ ",\n" ++ pad ++ two, out),
    Equal.sym(String, String.reverse.go(pad ++ two, mid), String.reverse.go(two, String.reverse.go(pad, mid)),
      rev_app(pad, two, mid)),
    Equal.sym(String, String.reverse.go(one ++ ",\n" ++ pad ++ two, out), String.reverse.go(pad ++ two, mid),
      rev_app(one, ",\n" ++ pad ++ two, out)))

# an element that is not the last
law cons_pretty.go:
  for +hd: V.Json
  for +tl: V.Json
  for +pad: String
  for +close: String
  for +out: String
  for +ih_h: {Print.pretty.onto(hd, pad, "", out) == String.reverse.go(pretty.go(hd, pad, ""), out) : String}
  for +ih_t: {Print.pretty.onto(tl, pad, close, Print.pretty.next(pad, String.reverse.go(pretty.go(hd, pad, ""), out)))
    == String.reverse.go(pretty.go(tl, pad, close), Print.pretty.next(pad, String.reverse.go(pretty.go(hd, pad, ""),
      out))) : String}
  {Print.pretty.onto(tl, pad, close, Print.pretty.next(pad, Print.pretty.onto(hd, pad, "", out)))
    == String.reverse.go(pretty.go(hd, pad, "") ++ ",\n" ++ pad ++ pretty.go(tl, pad, close), out) : String}

def cons_pretty.go(hd, tl, pad, close, out, ih_h, ih_t):
  +one = {pretty.go(hd, pad, "") : String}
  +two = {pretty.go(tl, pad, close) : String}
  +was = {Print.pretty.next(pad, String.reverse.go(one, out)) : String}
  Equal.trans(String, Print.pretty.onto(tl, pad, close, Print.pretty.next(pad, Print.pretty.onto(hd, pad, "", out))),
    Print.pretty.onto(tl, pad, close, was), String.reverse.go(one ++ ",\n" ++ pad ++ two, out),
    Equal.cong(String, String, zz => Print.pretty.onto(tl, pad, close, Print.pretty.next(pad, zz)),
      Print.pretty.onto(hd, pad, "", out), String.reverse.go(one, out), ih_h),
    Equal.trans(String, Print.pretty.onto(tl, pad, close, was), String.reverse.go(two, was),
      String.reverse.go(one ++ ",\n" ++ pad ++ two, out), ih_t, next_then(one, pad, two, out)))

# the last text of a chain, and what closes it
law close_onto:
  for +back: String
  for +one: String
  for +close: String
  for +out: String
  for +h_b: {back == String.reverse.go(one, out) : String}
  {String.reverse.go(close, back) == String.reverse.go(one ++ close, out) : String}

def close_onto(back, one, close, out, h_b):
  Equal.trans(String, String.reverse.go(close, back), String.reverse.go(close, String.reverse.go(one, out)),
    String.reverse.go(one ++ close, out),
    Equal.cong(String, String, zz => String.reverse.go(close, zz), back, String.reverse.go(one, out), h_b),
    Equal.sym(String, String.reverse.go(one ++ close, out), String.reverse.go(close, String.reverse.go(one, out)),
      rev_app(one, close, out)))

# a chain of elements
law cons_pretty:
  for +hd: V.Json
  for +tl: V.Json
  for +pad: String
  for +close: String
  for +out: String
  for +ih_h: {Print.pretty.onto(hd, pad, "", out) == String.reverse.go(pretty.go(hd, pad, ""), out) : String}
  for +ih_t: {Print.pretty.onto(tl, pad, close, Print.pretty.next(pad, String.reverse.go(pretty.go(hd, pad, ""), out)))
    == String.reverse.go(pretty.go(tl, pad, close), Print.pretty.next(pad, String.reverse.go(pretty.go(hd, pad, ""),
      out))) : String}
  {Print.pretty.onto(V.JCons{hd, tl}, pad, close, out) == String.reverse.go(pretty.go(V.JCons{hd, tl}, pad, close),
    out) : String}

def cons_pretty(hd, tl, pad, close, out, ih_h, ih_t):
  match tl:
    case V.JNil{}:
      close_onto(Print.pretty.onto(hd, pad, "", out), pretty.go(hd, pad, ""), close, out, ih_h)
    case V.JNull{}:
      cons_pretty.go(hd, V.JNull{}, pad, close, out, ih_h, ih_t)
    case V.JBool{b0}:
      cons_pretty.go(hd, V.JBool{b0}, pad, close, out, ih_h, ih_t)
    case V.JNum{r0}:
      cons_pretty.go(hd, V.JNum{r0}, pad, close, out, ih_h, ih_t)
    case V.JStr{s0}:
      cons_pretty.go(hd, V.JStr{s0}, pad, close, out, ih_h, ih_t)
    case V.JArr{+c0}:
      cons_pretty.go(hd, V.JArr{c0}, pad, close, out, ih_h, ih_t)
    case V.JObj{+p0}:
      cons_pretty.go(hd, V.JObj{p0}, pad, close, out, ih_h, ih_t)
    case V.JCons{+h0, +t0}:
      cons_pretty.go(hd, V.JCons{h0, t0}, pad, close, out, ih_h, ih_t)
    case V.JPair{+k0, +v0, +r0}:
      cons_pretty.go(hd, V.JPair{k0, v0, r0}, pad, close, out, ih_h, ih_t)
    case V.JSpan{+s0, +n0}:
      cons_pretty.go(hd, V.JSpan{s0, n0}, pad, close, out, ih_h, ih_t)
    case V.JBind{+s0, +n0, +v0, +r0}:
      cons_pretty.go(hd, V.JBind{s0, n0, v0, r0}, pad, close, out, ih_h, ih_t)

# a member: its key's text `key`, a colon, a space and its value. `qq` is the
# key's text as the walk put it onto `out`
law member_pretty:
  for +qq: String
  for +key: String
  for +vv: V.Json
  for +pad: String
  for +out: String
  for +hq: {qq == String.reverse.go(key, out) : String}
  for +ih_v: {Print.pretty.onto(vv, pad, "", SCon{' ', SCon{':', String.reverse.go(key, out)}})
    == String.reverse.go(pretty.go(vv, pad, ""), SCon{' ', SCon{':', String.reverse.go(key, out)}}) : String}
  {Print.pretty.onto(vv, pad, "", SCon{' ', SCon{':', qq}})
    == String.reverse.go(key ++ ": " ++ pretty.go(vv, pad, ""), out) : String}

def member_pretty(qq, key, vv, pad, out, hq, ih_v):
  +was = {String.reverse.go(key, out) : String}
  +two = {pretty.go(vv, pad, "") : String}
  Equal.trans(String, Print.pretty.onto(vv, pad, "", SCon{' ', SCon{':', qq}}), Print.pretty.onto(vv, pad, "",
    SCon{' ', SCon{':', was}}), String.reverse.go(key ++ ": " ++ two, out),
    Equal.cong(String, String, zz => Print.pretty.onto(vv, pad, "", SCon{' ', SCon{':', zz}}), qq, was, hq),
    Equal.trans(String, Print.pretty.onto(vv, pad, "", SCon{' ', SCon{':', was}}), String.reverse.go(two, SCon{' ',
      SCon{':', was}}), String.reverse.go(key ++ ": " ++ two, out), ih_v, then(key, ':', " " ++ two, out)))

# the last member, and what closes the chain
law member_close:
  for +qq: String
  for +key: String
  for +vv: V.Json
  for +pad: String
  for +close: String
  for +out: String
  for +hq: {qq == String.reverse.go(key, out) : String}
  for +ih_v: {Print.pretty.onto(vv, pad, "", SCon{' ', SCon{':', String.reverse.go(key, out)}})
    == String.reverse.go(pretty.go(vv, pad, ""), SCon{' ', SCon{':', String.reverse.go(key, out)}}) : String}
  {String.reverse.go(close, Print.pretty.onto(vv, pad, "", SCon{' ', SCon{':', qq}}))
    == String.reverse.go(key ++ ": " ++ pretty.go(vv, pad, "") ++ close, out) : String}

def member_close(qq, key, vv, pad, close, out, hq, ih_v):
  +two = {pretty.go(vv, pad, "") : String}
  +mem = {key ++ ": " ++ two : String}
  Equal.trans(String, String.reverse.go(close, Print.pretty.onto(vv, pad, "", SCon{' ', SCon{':', qq}})),
    String.reverse.go(mem ++ close, out), String.reverse.go(key ++ ": " ++ two ++ close, out),
    close_onto(Print.pretty.onto(vv, pad, "", SCon{' ', SCon{':', qq}}), mem, close, out, member_pretty(qq, key, vv,
      pad, out, hq, ih_v)),
    Equal.cong(String, String, zz => String.reverse.go(zz, out), mem ++ close, key ++ ": " ++ two ++ close, app3(key,
      ':', " " ++ two, close)))

# a member that is not the last
law pair_pretty.go:
  for +qq: String
  for +key: String
  for +vv: V.Json
  for +rr: V.Json
  for +pad: String
  for +close: String
  for +out: String
  for +hq: {qq == String.reverse.go(key, out) : String}
  for +ih_v: {Print.pretty.onto(vv, pad, "", SCon{' ', SCon{':', String.reverse.go(key, out)}})
    == String.reverse.go(pretty.go(vv, pad, ""), SCon{' ', SCon{':', String.reverse.go(key, out)}}) : String}
  for +ih_r: {Print.pretty.onto(rr, pad, close, Print.pretty.next(pad, String.reverse.go(key ++ ": " ++ pretty.go(vv,
    pad, ""), out))) == String.reverse.go(pretty.go(rr, pad, close), Print.pretty.next(pad,
      String.reverse.go(key ++ ": " ++ pretty.go(vv, pad, ""), out))) : String}
  {Print.pretty.onto(rr, pad, close, Print.pretty.next(pad, Print.pretty.onto(vv, pad, "", SCon{' ', SCon{':', qq}})))
    == String.reverse.go(key ++ ": " ++ pretty.go(vv, pad, "") ++ ",\n" ++ pad ++ pretty.go(rr, pad, close), out) :
      String}

def pair_pretty.go(qq, key, vv, rr, pad, close, out, hq, ih_v, ih_r):
  +two = {pretty.go(vv, pad, "") : String}
  +end = {pretty.go(rr, pad, close) : String}
  +mem = {key ++ ": " ++ two : String}
  +was = {Print.pretty.next(pad, String.reverse.go(mem, out)) : String}
  +all = {key ++ ": " ++ two ++ ",\n" ++ pad ++ end : String}
  Equal.trans(String, Print.pretty.onto(rr, pad, close, Print.pretty.next(pad, Print.pretty.onto(vv, pad, "", SCon{' ',
    SCon{':', qq}}))), Print.pretty.onto(rr, pad, close, was), String.reverse.go(all, out),
    Equal.cong(String, String, zz => Print.pretty.onto(rr, pad, close, Print.pretty.next(pad, zz)),
      Print.pretty.onto(vv, pad, "", SCon{' ', SCon{':', qq}}), String.reverse.go(mem, out), member_pretty(qq, key, vv,
        pad, out, hq, ih_v)),
    Equal.trans(String, Print.pretty.onto(rr, pad, close, was), String.reverse.go(end, was), String.reverse.go(all,
      out), ih_r,
      Equal.trans(String, String.reverse.go(end, was), String.reverse.go(mem ++ ",\n" ++ pad ++ end, out),
        String.reverse.go(all, out), next_then(mem, pad, end, out),
        Equal.cong(String, String, zz => String.reverse.go(zz, out), mem ++ ",\n" ++ pad ++ end, all, app3(key, ':',
          " " ++ two, ",\n" ++ pad ++ end)))))

# a chain of members, the first one with its own key
law pair_pretty:
  for +kk: String
  for +vv: V.Json
  for +rr: V.Json
  for +pad: String
  for +close: String
  for +out: String
  for +ih_v: {Print.pretty.onto(vv, pad, "", SCon{' ', SCon{':', String.reverse.go(quote(kk), out)}})
    == String.reverse.go(pretty.go(vv, pad, ""), SCon{' ', SCon{':', String.reverse.go(quote(kk), out)}}) : String}
  for +ih_r: {Print.pretty.onto(rr, pad, close, Print.pretty.next(pad,
    String.reverse.go(quote(kk) ++ ": " ++ pretty.go(vv,
    pad, ""), out))) == String.reverse.go(pretty.go(rr, pad, close), Print.pretty.next(pad,
      String.reverse.go(quote(kk) ++ ": " ++ pretty.go(vv, pad, ""), out))) : String}
  {Print.pretty.onto(V.JPair{kk, vv, rr}, pad, close, out)
    == String.reverse.go(pretty.go(V.JPair{kk, vv, rr}, pad, close), out) : String}

def pair_pretty(kk, vv, rr, pad, close, out, ih_v, ih_r):
  match rr:
    case V.JNil{}:
      member_close(Print.quote.onto(kk, out), quote(kk), vv, pad, close, out, quote_onto(kk, out), ih_v)
    case V.JNull{}:
      pair_pretty.go(Print.quote.onto(kk, out), quote(kk), vv, V.JNull{}, pad, close, out, quote_onto(kk, out), ih_v,
        ih_r)
    case V.JBool{b0}:
      pair_pretty.go(Print.quote.onto(kk, out), quote(kk), vv, V.JBool{b0}, pad, close, out, quote_onto(kk, out), ih_v,
        ih_r)
    case V.JNum{r0}:
      pair_pretty.go(Print.quote.onto(kk, out), quote(kk), vv, V.JNum{r0}, pad, close, out, quote_onto(kk, out), ih_v,
        ih_r)
    case V.JStr{s0}:
      pair_pretty.go(Print.quote.onto(kk, out), quote(kk), vv, V.JStr{s0}, pad, close, out, quote_onto(kk, out), ih_v,
        ih_r)
    case V.JArr{+c0}:
      pair_pretty.go(Print.quote.onto(kk, out), quote(kk), vv, V.JArr{c0}, pad, close, out, quote_onto(kk, out), ih_v,
        ih_r)
    case V.JObj{+p0}:
      pair_pretty.go(Print.quote.onto(kk, out), quote(kk), vv, V.JObj{p0}, pad, close, out, quote_onto(kk, out), ih_v,
        ih_r)
    case V.JCons{+h0, +t0}:
      pair_pretty.go(Print.quote.onto(kk, out), quote(kk), vv, V.JCons{h0, t0}, pad, close, out, quote_onto(kk, out),
        ih_v, ih_r)
    case V.JPair{+k0, +v0, +r0}:
      pair_pretty.go(Print.quote.onto(kk, out), quote(kk), vv, V.JPair{k0, v0, r0}, pad, close, out, quote_onto(kk,
        out), ih_v, ih_r)
    case V.JSpan{+s0, +n0}:
      pair_pretty.go(Print.quote.onto(kk, out), quote(kk), vv, V.JSpan{s0, n0}, pad, close, out, quote_onto(kk, out),
        ih_v, ih_r)
    case V.JBind{+s0, +n0, +v0, +r0}:
      pair_pretty.go(Print.quote.onto(kk, out), quote(kk), vv, V.JBind{s0, n0, v0, r0}, pad, close, out, quote_onto(kk,
        out), ih_v, ih_r)

# a chain of members, the first one keyed by a span
law bind_pretty:
  for +src: String
  for +nn: U32
  for +vv: V.Json
  for +rr: V.Json
  for +pad: String
  for +close: String
  for +out: String
  for +ih_v: {Print.pretty.onto(vv, pad, "", SCon{' ', SCon{':', String.reverse.go(quote(V.span.str(src, nn,
    U32.is_zero(nn))), out)}})
    == String.reverse.go(pretty.go(vv, pad, ""), SCon{' ', SCon{':', String.reverse.go(quote(V.span.str(src, nn,
      U32.is_zero(nn))), out)}}) : String}
  for +ih_r: {Print.pretty.onto(rr, pad, close, Print.pretty.next(pad, String.reverse.go(quote(V.span.str(src, nn,
    U32.is_zero(nn))) ++ ": " ++ pretty.go(vv,
    pad, ""), out))) == String.reverse.go(pretty.go(rr, pad, close), Print.pretty.next(pad,
      String.reverse.go(quote(V.span.str(src, nn, U32.is_zero(nn))) ++ ": " ++ pretty.go(vv, pad, ""), out))) : String}
  {Print.pretty.onto(V.JBind{src, nn, vv, rr}, pad, close, out)
    == String.reverse.go(pretty.go(V.JBind{src, nn, vv, rr}, pad, close), out) : String}

def bind_pretty(src, nn, vv, rr, pad, close, out, ih_v, ih_r):
  match rr:
    case V.JNil{}:
      member_close(Print.quote.span(src, nn, out), quote(V.span.str(src, nn, U32.is_zero(nn))), vv, pad, close, out,
        quote_span(src, nn, out), ih_v)
    case V.JNull{}:
      pair_pretty.go(Print.quote.span(src, nn, out), quote(V.span.str(src, nn, U32.is_zero(nn))), vv, V.JNull{}, pad,
        close, out, quote_span(src, nn, out), ih_v, ih_r)
    case V.JBool{b0}:
      pair_pretty.go(Print.quote.span(src, nn, out), quote(V.span.str(src, nn, U32.is_zero(nn))), vv, V.JBool{b0}, pad,
        close, out, quote_span(src, nn, out), ih_v, ih_r)
    case V.JNum{r0}:
      pair_pretty.go(Print.quote.span(src, nn, out), quote(V.span.str(src, nn, U32.is_zero(nn))), vv, V.JNum{r0}, pad,
        close, out, quote_span(src, nn, out), ih_v, ih_r)
    case V.JStr{s0}:
      pair_pretty.go(Print.quote.span(src, nn, out), quote(V.span.str(src, nn, U32.is_zero(nn))), vv, V.JStr{s0}, pad,
        close, out, quote_span(src, nn, out), ih_v, ih_r)
    case V.JArr{+c0}:
      pair_pretty.go(Print.quote.span(src, nn, out), quote(V.span.str(src, nn, U32.is_zero(nn))), vv, V.JArr{c0}, pad,
        close, out, quote_span(src, nn, out), ih_v, ih_r)
    case V.JObj{+p0}:
      pair_pretty.go(Print.quote.span(src, nn, out), quote(V.span.str(src, nn, U32.is_zero(nn))), vv, V.JObj{p0}, pad,
        close, out, quote_span(src, nn, out), ih_v, ih_r)
    case V.JCons{+h0, +t0}:
      pair_pretty.go(Print.quote.span(src, nn, out), quote(V.span.str(src, nn, U32.is_zero(nn))), vv, V.JCons{h0, t0},
        pad, close, out, quote_span(src, nn, out), ih_v, ih_r)
    case V.JPair{+k0, +v0, +r0}:
      pair_pretty.go(Print.quote.span(src, nn, out), quote(V.span.str(src, nn, U32.is_zero(nn))), vv, V.JPair{k0, v0,
        r0}, pad, close, out, quote_span(src, nn, out), ih_v, ih_r)
    case V.JSpan{+s0, +n0}:
      pair_pretty.go(Print.quote.span(src, nn, out), quote(V.span.str(src, nn, U32.is_zero(nn))), vv, V.JSpan{s0, n0},
        pad, close, out, quote_span(src, nn, out), ih_v, ih_r)
    case V.JBind{+s0, +n0, +v0, +r0}:
      pair_pretty.go(Print.quote.span(src, nn, out), quote(V.span.str(src, nn, U32.is_zero(nn))), vv, V.JBind{s0, n0,
        v0, r0}, pad, close, out, quote_span(src, nn, out), ih_v, ih_r)

# a chain of elements in its brackets
law arr_pretty.go:
  for +cc: V.Json
  for +pad: String
  for +out: String
  for +ih: {Print.pretty.onto(cc, "  " ++ pad, "\n" ++ pad, String.reverse.go("  " ++ pad, SCon{'\n', SCon{'[',
    out}})) ==
    String.reverse.go(pretty.go(cc, "  " ++ pad, "\n" ++ pad), String.reverse.go("  " ++ pad, SCon{'\n', SCon{'[',
      out}})) : String}
  {SCon{']', Print.pretty.onto(cc, "  " ++ pad, "\n" ++ pad, String.reverse.go("  " ++ pad, SCon{'\n', SCon{'[',
    out}}))} ==
    String.reverse.go("[\n" ++ ("  " ++ pad) ++ pretty.go(cc, "  " ++ pad, "\n" ++ pad) ++ "]", out) : String}

def arr_pretty.go(cc, pad, out, ih):
  +inn = {"  " ++ pad : String}
  +two = {pretty.go(cc, inn, "\n" ++ pad) : String}
  +fst = {SCon{'\n', SCon{'[', out}} : String}
  +was = {String.reverse.go(inn, fst) : String}
  Equal.trans(String, SCon{']', Print.pretty.onto(cc, inn, "\n" ++ pad, was)}, String.reverse.go(two ++ "]", was),
    String.reverse.go(inn ++ two ++ "]", fst),
    close_onto(Print.pretty.onto(cc, inn, "\n" ++ pad, was), two, "]", was, ih),
    Equal.sym(String, String.reverse.go(inn ++ two ++ "]", fst), String.reverse.go(two ++ "]", was), rev_app(inn,
      two ++ "]", fst)))

# elements in brackets, or empty brackets
law arr_pretty:
  for +cc: V.Json
  for +pad: String
  for +close: String
  for +out: String
  for +ih: {Print.pretty.onto(cc, "  " ++ pad, "\n" ++ pad, String.reverse.go("  " ++ pad, SCon{'\n', SCon{'[',
    out}})) ==
    String.reverse.go(pretty.go(cc, "  " ++ pad, "\n" ++ pad), String.reverse.go("  " ++ pad, SCon{'\n', SCon{'[',
      out}})) : String}
  {Print.pretty.onto(V.JArr{cc}, pad, close, out) == String.reverse.go(pretty.go(V.JArr{cc}, pad, close), out) :
    String}

def arr_pretty(cc, pad, close, out, ih):
  match cc:
    case V.JNil{}:
      {==}
    case V.JNull{}:
      arr_pretty.go(V.JNull{}, pad, out, ih)
    case V.JBool{b0}:
      arr_pretty.go(V.JBool{b0}, pad, out, ih)
    case V.JNum{r0}:
      arr_pretty.go(V.JNum{r0}, pad, out, ih)
    case V.JStr{s0}:
      arr_pretty.go(V.JStr{s0}, pad, out, ih)
    case V.JArr{+c0}:
      arr_pretty.go(V.JArr{c0}, pad, out, ih)
    case V.JObj{+p0}:
      arr_pretty.go(V.JObj{p0}, pad, out, ih)
    case V.JCons{+h0, +t0}:
      arr_pretty.go(V.JCons{h0, t0}, pad, out, ih)
    case V.JPair{+k0, +v0, +r0}:
      arr_pretty.go(V.JPair{k0, v0, r0}, pad, out, ih)
    case V.JSpan{+s0, +n0}:
      arr_pretty.go(V.JSpan{s0, n0}, pad, out, ih)
    case V.JBind{+s0, +n0, +v0, +r0}:
      arr_pretty.go(V.JBind{s0, n0, v0, r0}, pad, out, ih)

# a chain of members in its brackets
law obj_pretty.go:
  for +cc: V.Json
  for +pad: String
  for +out: String
  for +ih: {Print.pretty.onto(cc, "  " ++ pad, "\n" ++ pad, String.reverse.go("  " ++ pad, SCon{'\n', SCon{'{',
    out}})) ==
    String.reverse.go(pretty.go(cc, "  " ++ pad, "\n" ++ pad), String.reverse.go("  " ++ pad, SCon{'\n', SCon{'{',
      out}})) : String}
  {SCon{'}', Print.pretty.onto(cc, "  " ++ pad, "\n" ++ pad, String.reverse.go("  " ++ pad, SCon{'\n', SCon{'{',
    out}}))} ==
    String.reverse.go("{\n" ++ ("  " ++ pad) ++ pretty.go(cc, "  " ++ pad, "\n" ++ pad) ++ "}", out) : String}

def obj_pretty.go(cc, pad, out, ih):
  +inn = {"  " ++ pad : String}
  +two = {pretty.go(cc, inn, "\n" ++ pad) : String}
  +fst = {SCon{'\n', SCon{'{', out}} : String}
  +was = {String.reverse.go(inn, fst) : String}
  Equal.trans(String, SCon{'}', Print.pretty.onto(cc, inn, "\n" ++ pad, was)}, String.reverse.go(two ++ "}", was),
    String.reverse.go(inn ++ two ++ "}", fst),
    close_onto(Print.pretty.onto(cc, inn, "\n" ++ pad, was), two, "}", was, ih),
    Equal.sym(String, String.reverse.go(inn ++ two ++ "}", fst), String.reverse.go(two ++ "}", was), rev_app(inn,
      two ++ "}", fst)))

# members in brackets, or empty brackets
law obj_pretty:
  for +cc: V.Json
  for +pad: String
  for +close: String
  for +out: String
  for +ih: {Print.pretty.onto(cc, "  " ++ pad, "\n" ++ pad, String.reverse.go("  " ++ pad, SCon{'\n', SCon{'{',
    out}})) ==
    String.reverse.go(pretty.go(cc, "  " ++ pad, "\n" ++ pad), String.reverse.go("  " ++ pad, SCon{'\n', SCon{'{',
      out}})) : String}
  {Print.pretty.onto(V.JObj{cc}, pad, close, out) == String.reverse.go(pretty.go(V.JObj{cc}, pad, close), out) :
    String}

def obj_pretty(cc, pad, close, out, ih):
  match cc:
    case V.JNil{}:
      {==}
    case V.JNull{}:
      obj_pretty.go(V.JNull{}, pad, out, ih)
    case V.JBool{b0}:
      obj_pretty.go(V.JBool{b0}, pad, out, ih)
    case V.JNum{r0}:
      obj_pretty.go(V.JNum{r0}, pad, out, ih)
    case V.JStr{s0}:
      obj_pretty.go(V.JStr{s0}, pad, out, ih)
    case V.JArr{+c0}:
      obj_pretty.go(V.JArr{c0}, pad, out, ih)
    case V.JObj{+p0}:
      obj_pretty.go(V.JObj{p0}, pad, out, ih)
    case V.JCons{+h0, +t0}:
      obj_pretty.go(V.JCons{h0, t0}, pad, out, ih)
    case V.JPair{+k0, +v0, +r0}:
      obj_pretty.go(V.JPair{k0, v0, r0}, pad, out, ih)
    case V.JSpan{+s0, +n0}:
      obj_pretty.go(V.JSpan{s0, n0}, pad, out, ih)
    case V.JBind{+s0, +n0, +v0, +r0}:
      obj_pretty.go(V.JBind{s0, n0, v0, r0}, pad, out, ih)

# pretty.onto puts a value's text onto `out`, backwards
law pretty_onto:
  for +val: V.Json
  for +pad: String
  for +close: String
  for +out: String
  {Print.pretty.onto(val, pad, close, out) == String.reverse.go(pretty.go(val, pad, close), out) : String}

def pretty_onto(val, pad, close, out):
  match val:
    case V.JNull{}:
      {==}
    case V.JBool{True{}}:
      {==}
    case V.JBool{False{}}:
      {==}
    case V.JNum{raw}:
      {==}
    case V.JStr{txt}:
      quote_onto(txt, out)
    case V.JSpan{src, nn}:
      quote_span(src, nn, out)
    case V.JArr{+cc}:
      arr_pretty(cc, pad, close, out, pretty_onto(cc, "  " ++ pad, "\n" ++ pad, String.reverse.go("  " ++ pad,
        SCon{'\n', SCon{'[', out}})))
    case V.JObj{+cc}:
      obj_pretty(cc, pad, close, out, pretty_onto(cc, "  " ++ pad, "\n" ++ pad, String.reverse.go("  " ++ pad,
        SCon{'\n', SCon{'{', out}})))
    case V.JNil{}:
      {==}
    case V.JCons{+hd, +tl}:
      cons_pretty(hd, tl, pad, close, out, pretty_onto(hd, pad, "", out), pretty_onto(tl, pad, close,
        Print.pretty.next(pad, String.reverse.go(pretty.go(hd, pad, ""), out))))
    case V.JPair{+kk, +vv, +rr}:
      +key = {quote(kk) : String}
      pair_pretty(kk, vv, rr, pad, close, out, pretty_onto(vv, pad, "", SCon{' ', SCon{':', String.reverse.go(key,
        out)}}), pretty_onto(rr, pad, close, Print.pretty.next(pad, String.reverse.go(key ++ ": " ++ pretty.go(vv, pad,
          ""), out))))
    case V.JBind{+src, +nn, +vv, +rr}:
      +key = {quote(V.span.str(src, nn, U32.is_zero(nn))) : String}
      bind_pretty(src, nn, vv, rr, pad, close, out, pretty_onto(vv, pad, "", SCon{' ', SCon{':',
        String.reverse.go(key, out)}}), pretty_onto(rr, pad, close, Print.pretty.next(pad,
          String.reverse.go(key ++ ": " ++ pretty.go(vv, pad, ""), out))))

# the text pretty writes is the plain one
law pretty_plain:
  for +val: V.Json
  {Ezjson.pretty(val) == pretty(val) : String}

def pretty_plain(val):
  turned(Print.pretty.onto(val, "", "", ""), pretty(val), pretty_onto(val, "", "", ""))
