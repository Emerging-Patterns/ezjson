# src/print: a value as compact or indented JSON text.
import Base
import ./value.bend as V

def escape.nib.go(+nn: U32, digit: Bool) -> Char:
  match digit:
    case True{}:
      Char.from_u32(U32.add(48, nn))
    case False{}:
      Char.from_u32(U32.add(87, nn))

def escape.nib(+nn: U32) -> Char:
  escape.nib.go(nn, U32.is_lt(nn, 10))

def escape.u(+cp: U32) -> String:
  "\\u00" ++ String.from_list([escape.nib(U32.div(cp, 16)), escape.nib(U32.mod(cp, 16))])

def escape.rest.go(+cp: U32, ch: Char, ctrl: Bool) -> String:
  match ctrl:
    case True{}:
      escape.u(cp)
    case False{}:
      String.from_list([ch])

def escape.rest(+cp: U32, ch: Char) -> String:
  escape.rest.go(cp, ch, U32.is_lt(cp, 32))

# whether a code point is a Unicode scalar value: not a surrogate, and not
# past U+10FFFF. No UTF-8 JSON text can hold any other
def scalar(+cp: U32) -> Bool:
  Bool.not(Bool.or(Bool.and(U32.is_ge(cp, 55296), U32.is_le(cp, 57343)), U32.is_gt(cp, 1114111)))

# one scalar value, escaped when JSON requires it
def escape.plain(+cp: U32, ch: Char) -> String:
  Bool.pick(String, U32.is_eq(cp, 34), "\\\"",
  Bool.pick(String, U32.is_eq(cp, 92), "\\\\",
  Bool.pick(String, U32.is_eq(cp, 8), "\\b",
  Bool.pick(String, U32.is_eq(cp, 12), "\\f",
  Bool.pick(String, U32.is_eq(cp, 10), "\\n",
  Bool.pick(String, U32.is_eq(cp, 13), "\\r",
  Bool.pick(String, U32.is_eq(cp, 9), "\\t",
    escape.rest(cp, ch))))))))

# a scalar value as escape.plain writes it; any other code point as U+FFFD,
# as Go's encoding/json writes invalid UTF-8
def escape.scalar(+cp: U32, ch: Char, ok: Bool) -> String:
  match ok:
    case True{}:
      escape.plain(cp, ch)
    case False{}:
      String.from_list([Char.from_u32(65533)])

# one char of a string
def escape.char(+ch: Char) -> String:
  +cp = Char.to_u32(ch)
  escape.scalar(cp, ch, scalar(cp))

# --- one char onto a text built backwards ---
#
# escape.char makes each character a text of its own, which the walk would then
# turn around onto the text so far. escape.put puts the same characters straight
# on (proofs/lemmas/PutIsEscape.bend): most stand for themselves, and a short
# escape is two characters. Only a \u00XX and a U+FFFD are made as a text.

# a control: its short escape where it has one, else \u00XX
def escape.put.ff(ff: Bool, +cp: U32, out: String) -> String:
  match ff:
    case True{}:
      SCon{'f', SCon{'\\', out}}
    case False{}:
      String.reverse.go(escape.u(cp), out)

# a backspace
def escape.put.bs(bs: Bool, +cp: U32, out: String) -> String:
  match bs:
    case True{}:
      SCon{'b', SCon{'\\', out}}
    case False{}:
      escape.put.ff(U32.is_eq(cp, 12), cp, out)

# a carriage return
def escape.put.cr(cr: Bool, +cp: U32, out: String) -> String:
  match cr:
    case True{}:
      SCon{'r', SCon{'\\', out}}
    case False{}:
      escape.put.bs(U32.is_eq(cp, 8), cp, out)

# a tab
def escape.put.tab(tab: Bool, +cp: U32, out: String) -> String:
  match tab:
    case True{}:
      SCon{'t', SCon{'\\', out}}
    case False{}:
      escape.put.cr(U32.is_eq(cp, 13), cp, out)

# a line feed
def escape.put.lf(lf: Bool, +cp: U32, out: String) -> String:
  match lf:
    case True{}:
      SCon{'n', SCon{'\\', out}}
    case False{}:
      escape.put.tab(U32.is_eq(cp, 9), cp, out)

# a scalar value is itself; any other code point is escape.char's U+FFFD
def escape.put.plain(plain: Bool, ch: Char, out: String) -> String:
  match plain:
    case True{}:
      SCon{ch, out}
    case False{}:
      String.reverse.go(escape.char(ch), out)

# a backslash is escaped
def escape.put.back(back: Bool, +cp: U32, out: String) -> String:
  match back:
    case True{}:
      SCon{'\\', SCon{'\\', out}}
    case False{}:
      escape.put.plain(scalar(cp), Chr{cp}, out)

# a quotation mark is escaped
def escape.put.quote(quote: Bool, +cp: U32, out: String) -> String:
  match quote:
    case True{}:
      SCon{'"', SCon{'\\', out}}
    case False{}:
      escape.put.back(U32.is_eq(cp, 92), cp, out)

# so is a control
def escape.put.ctl(ctl: Bool, +cp: U32, out: String) -> String:
  match ctl:
    case True{}:
      escape.put.lf(U32.is_eq(cp, 10), cp, out)
    case False{}:
      escape.put.quote(U32.is_eq(cp, 34), cp, out)

# one char of a string onto a text built backwards
def escape.put(ch: Char, out: String) -> String:
  match ch:
    case Chr{+cp}:
      escape.put.ctl(U32.is_lt(cp, 32), cp, out)

# --- the walks ---
#
# A text is built backwards: each walk puts what it writes, last char first, in
# front of the text so far, and the whole text is turned around once at the
# end. So a long string, array or object is a loop, and only nesting uses the
# stack.

# the chars of a string with quotes, backslashes, and controls escaped
def escape.onto(txt: String, out: String) -> String:
  match txt:
    case SNil{}:
      out
    case SCon{c, t}:
      escape.onto(t, escape.put(c, out))

# escape.onto for the first `nn` chars of `src`
def escape.span(src: String, +nn: U32, zero: Bool, out: String) -> String:
  match src zero:
    case s True{}:
      out
    case SNil{} False{}:
      out
    case SCon{c, t} False{}:
      escape.span(t, U32.sub(nn, 1), U32.is_zero(U32.sub(nn, 1)), escape.put(c, out))

# a string in quotes, escaped
def quote.onto(txt: String, out: String) -> String:
  SCon{'"', escape.onto(txt, SCon{'"', out})}

# quote.onto for the first `nn` chars of `src`
def quote.span(src: String, +nn: U32, out: String) -> String:
  SCon{'"', escape.span(src, nn, U32.is_zero(nn), SCon{'"', out})}

# a value as compact JSON
def print.onto(val: V.Json, out: String) -> String:
  match val:
    case V.JNull{}:
      String.reverse.go("null", out)
    case V.JBool{True{}}:
      String.reverse.go("true", out)
    case V.JBool{False{}}:
      String.reverse.go("false", out)
    case V.JNum{raw}:
      String.reverse.go(raw, out)
    case V.JStr{s}:
      quote.onto(s, out)
    case V.JSpan{src, n}:
      quote.span(src, n, out)
    case V.JArr{items}:
      SCon{']', print.onto(items, SCon{'[', out})}
    case V.JObj{pairs}:
      SCon{'}', print.onto(pairs, SCon{'{', out})}
    case V.JNil{}:
      out
    case V.JCons{h, V.JNil{}}:
      print.onto(h, out)
    case V.JCons{h, t}:
      print.onto(t, SCon{',', print.onto(h, out)})
    case V.JPair{k, v, V.JNil{}}:
      print.onto(v, SCon{':', quote.onto(k, out)})
    case V.JPair{k, v, r}:
      print.onto(r, SCon{',', print.onto(v, SCon{':', quote.onto(k, out)})})
    case V.JBind{src, n, v, V.JNil{}}:
      print.onto(v, SCon{':', quote.span(src, n, out)})
    case V.JBind{src, n, v, r}:
      print.onto(r, SCon{',', print.onto(v, SCon{':', quote.span(src, n, out)})})

# a value as compact JSON
def print(val: V.Json) -> String:
  String.reverse.go(print.onto(val, ""), "")

# a comma, and the newline and `pad` the next element or member starts with
def pretty.next(pad: String, out: String) -> String:
  String.reverse.go(pad, SCon{'\n', SCon{',', out}})

# a value as indented JSON. `pad` is the spaces a value's lines start with,
# after their newline. For a chain of cells, a newline and `pad` start each
# element or member, and `close` follows the last one, before the bracket
def pretty.onto(val: V.Json, +pad: String, +close: String, out: String) -> String:
  match val:
    case V.JNull{}:
      String.reverse.go("null", out)
    case V.JBool{True{}}:
      String.reverse.go("true", out)
    case V.JBool{False{}}:
      String.reverse.go("false", out)
    case V.JNum{raw}:
      String.reverse.go(raw, out)
    case V.JStr{s}:
      quote.onto(s, out)
    case V.JSpan{src, n}:
      quote.span(src, n, out)
    case V.JArr{V.JNil{}}:
      SCon{']', SCon{'[', out}}
    case V.JArr{items}:
      +inner = "  " ++ pad
      SCon{']', pretty.onto(items, inner, "\n" ++ pad, String.reverse.go(inner, SCon{'\n', SCon{'[', out}}))}
    case V.JObj{V.JNil{}}:
      SCon{'}', SCon{'{', out}}
    case V.JObj{pairs}:
      +inner = "  " ++ pad
      SCon{'}', pretty.onto(pairs, inner, "\n" ++ pad, String.reverse.go(inner, SCon{'\n', SCon{'{', out}}))}
    case V.JNil{}:
      out
    case V.JCons{h, V.JNil{}}:
      String.reverse.go(close, pretty.onto(h, pad, "", out))
    case V.JCons{h, t}:
      pretty.onto(t, pad, close, pretty.next(pad, pretty.onto(h, pad, "", out)))
    case V.JPair{k, v, V.JNil{}}:
      String.reverse.go(close, pretty.onto(v, pad, "", SCon{' ', SCon{':', quote.onto(k, out)}}))
    case V.JPair{k, v, r}:
      pretty.onto(r, pad, close, pretty.next(pad, pretty.onto(v, pad, "", SCon{' ', SCon{':', quote.onto(k, out)}})))
    case V.JBind{src, n, v, V.JNil{}}:
      String.reverse.go(close, pretty.onto(v, pad, "", SCon{' ', SCon{':', quote.span(src, n, out)}}))
    case V.JBind{src, n, v, r}:
      pretty.onto(r, pad, close, pretty.next(pad, pretty.onto(v, pad, "", SCon{' ', SCon{':', quote.span(src, n,
        out)}})))

# a value as JSON indented two spaces a level, one element or member a line
def pretty(val: V.Json) -> String:
  String.reverse.go(pretty.onto(val, "", "", ""), "")
