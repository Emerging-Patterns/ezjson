# src/read: a JSON text as a value in one walk, each token handled where it
# ends. What the tokens are and where they may stand is src/lex.bend's and
# src/parse.bend's to say (laws/ReaderFollowsTokens.bend).
import Base
import ../ezjson/src/value.bend as V
import ../ezjson/src/lex.bend as Lex
import ../ezjson/src/parse.bend as Parse

# what is being read into: nothing yet, the finished root, or the innermost
# open array or object
type Frame is Data:
  FArr{items: V.Json, slot: Parse.Slot}
  FObj{pairs: V.Json, key: String, slot: Parse.Slot}

type Top is Data:
  Start{}
  Root{val: V.Json}
  Open{frame: Frame}

# the reader's state: what the characters are inside of, those of an open word
# or string, last first, and what is open, innermost first
type Read is Data:
  Read{mode: Lex.Mode, buf: List<&2, Char>, top: Top, more: List<&2, Frame>}

# a rejected text
def bad() -> Read:
  Read{Lex.Bad{}, [], Start{}, []}

# between tokens, with these open
def idle(top: Top, more: List<&2, Frame>) -> Read:
  Read{Lex.Idle{}, [], top, more}

# a finished value lands in what is open, or becomes the root
def put(val: V.Json, top: Top, more: List<&2, Frame>) -> Read:
  match top:
    case Start{}:
      idle(Root{val}, [])
    case Open{FArr{items, Parse.SValue{}}}:
      idle(Open{FArr{V.JCons{val, items}, Parse.SComma{}}}, more)
    case Open{FObj{pairs, key, Parse.SValue{}}}:
      idle(Open{FObj{V.JPair{key, val, pairs}, "", Parse.SComma{}}}, more)
    case _:
      bad()

# a string: a name where one has to be, else a value
def put.str(txt: String, top: Top, more: List<&2, Frame>) -> Read:
  match top:
    case Open{FObj{pairs, _, Parse.SKey{}}}:
      idle(Open{FObj{pairs, txt, Parse.SColon{}}}, more)
    case other:
      put(V.JStr{txt}, other, more)

# a value closed: it lands in what was open around it
def put.closed(val: V.Json, more: List<&2, Frame>) -> Read:
  match more:
    case Nil{}:
      idle(Root{val}, [])
    case Con{frame, rest}:
      put(val, Open{frame}, rest)

# a `[` or a `{`, where a value has to be
def open(frame: Frame, top: Top, more: List<&2, Frame>) -> Read:
  match top:
    case Start{}:
      idle(Open{frame}, [])
    case Open{FArr{items, Parse.SValue{}}}:
      idle(Open{frame}, FArr{items, Parse.SValue{}} <> more)
    case Open{FObj{pairs, key, Parse.SValue{}}}:
      idle(Open{frame}, FObj{pairs, key, Parse.SValue{}} <> more)
    case _:
      bad()

# a `]`, in an array that is empty or just after a value
def close.arr(top: Top, more: List<&2, Frame>) -> Read:
  match top:
    case Open{FArr{V.JNil{}, Parse.SValue{}}}:
      put.closed(V.JArr{V.JNil{}}, more)
    case Open{FArr{items, Parse.SComma{}}}:
      put.closed(V.JArr{V.reverse(items, V.JNil{})}, more)
    case _:
      bad()

# a `}`, in an object that is empty or just after a value
def close.obj(top: Top, more: List<&2, Frame>) -> Read:
  match top:
    case Open{FObj{V.JNil{}, _, Parse.SKey{}}}:
      put.closed(V.JObj{V.JNil{}}, more)
    case Open{FObj{pairs, _, Parse.SComma{}}}:
      put.closed(V.JObj{V.reverse(pairs, V.JNil{})}, more)
    case _:
      bad()

# a `,` after a value
def comma(top: Top, more: List<&2, Frame>) -> Read:
  match top:
    case Open{FArr{items, Parse.SComma{}}}:
      idle(Open{FArr{items, Parse.SValue{}}}, more)
    case Open{FObj{pairs, _, Parse.SComma{}}}:
      idle(Open{FObj{pairs, "", Parse.SKey{}}}, more)
    case _:
      bad()

# a `:` after a name
def colon(top: Top, more: List<&2, Frame>) -> Read:
  match top:
    case Open{FObj{pairs, key, Parse.SColon{}}}:
      idle(Open{FObj{pairs, key, Parse.SValue{}}}, more)
    case _:
      bad()

# a bracket, a comma or a colon
def punct(tok: Lex.Tok, top: Top, more: List<&2, Frame>) -> Read:
  match tok:
    case Lex.TOpenArr{}:
      open(FArr{V.JNil{}, Parse.SValue{}}, top, more)
    case Lex.TOpenObj{}:
      open(FObj{V.JNil{}, "", Parse.SKey{}}, top, more)
    case Lex.TCloseArr{}:
      close.arr(top, more)
    case Lex.TCloseObj{}:
      close.obj(top, more)
    case Lex.TColon{}:
      colon(top, more)
    case Lex.TComma{}:
      comma(top, more)
    case _:
      bad()

# a character between tokens
def between(cls: Lex.Class, ch: Char, top: Top, more: List<&2, Frame>) -> Read:
  match cls:
    case Lex.CPunct{tok}:
      punct(tok, top, more)
    case Lex.CQuote{}:
      Read{Lex.Str{}, [], top, more}
    case Lex.CSpace{}:
      idle(top, more)
    case Lex.CBack{}:
      bad()
    case Lex.COther{}:
      Read{Lex.Word{}, [ch], top, more}

# the first of these that holds says what a character is
def kind.at(
  arr: Bool,
  arr_end: Bool,
  obj: Bool,
  obj_end: Bool,
  colon: Bool,
  comma: Bool,
  quote: Bool,
  back: Bool,
  space: Bool,
  feed: Bool,
  ret: Bool,
  tab: Bool
) -> Lex.Class:
  match arr arr_end obj obj_end colon comma quote back space feed ret tab:
    case True{} _ _ _ _ _ _ _ _ _ _ _:
      Lex.CPunct{Lex.TOpenArr{}}
    case False{} True{} _ _ _ _ _ _ _ _ _ _:
      Lex.CPunct{Lex.TCloseArr{}}
    case False{} False{} True{} _ _ _ _ _ _ _ _ _:
      Lex.CPunct{Lex.TOpenObj{}}
    case False{} False{} False{} True{} _ _ _ _ _ _ _ _:
      Lex.CPunct{Lex.TCloseObj{}}
    case False{} False{} False{} False{} True{} _ _ _ _ _ _ _:
      Lex.CPunct{Lex.TColon{}}
    case False{} False{} False{} False{} False{} True{} _ _ _ _ _ _:
      Lex.CPunct{Lex.TComma{}}
    case False{} False{} False{} False{} False{} False{} True{} _ _ _ _ _:
      Lex.CQuote{}
    case False{} False{} False{} False{} False{} False{} False{} True{} _ _ _ _:
      Lex.CBack{}
    case False{} False{} False{} False{} False{} False{} False{} False{} True{} _ _ _:
      Lex.CSpace{}
    case False{} False{} False{} False{} False{} False{} False{} False{} False{} True{} _ _:
      Lex.CSpace{}
    case False{} False{} False{} False{} False{} False{} False{} False{} False{} False{} True{} _:
      Lex.CSpace{}
    case False{} False{} False{} False{} False{} False{} False{} False{} False{} False{} False{} True{}:
      Lex.CSpace{}
    case False{} False{} False{} False{} False{} False{} False{} False{} False{} False{} False{} False{}:
      Lex.COther{}

# what a character is, as Lex.classify says it, leaving off at the answer
def kind(+cp: U32) -> Lex.Class:
  kind.at(U32.is_eq(cp, 91), U32.is_eq(cp, 93), U32.is_eq(cp, 123), U32.is_eq(cp, 125), U32.is_eq(cp, 58),
    U32.is_eq(cp, 44), U32.is_eq(cp, 34), U32.is_eq(cp, 92), U32.is_eq(cp, 32), U32.is_eq(cp, 10),
    U32.is_eq(cp, 13), U32.is_eq(cp, 9))

# null, true or false; anything else is no word
def literal(null: Bool, true: Bool, false: Bool) -> Maybe<&2, V.Json>:
  match null true false:
    case True{} _ _:
      Some{V.JNull{}}
    case False{} True{} _:
      Some{V.JBool{True{}}}
    case False{} False{} True{}:
      Some{V.JBool{False{}}}
    case False{} False{} False{}:
      None{}

def word.at(+raw: String, num: Bool) -> Maybe<&2, V.Json>:
  match num:
    case True{}:
      Some{V.JNum{raw}}
    case False{}:
      literal(V.find.eq(raw, "null"), V.find.eq(raw, "true"), V.find.eq(raw, "false"))

# a bare word as a value; none when it is no JSON
def word(+raw: String) -> Maybe<&2, V.Json>:
  word.at(raw, V.num.ok(raw))

def put.word(val: Maybe<&2, V.Json>, top: Top, more: List<&2, Frame>) -> Read:
  match val:
    case Some{val}:
      put(val, top, more)
    case None{}:
      bad()

# the character that ended a word, once the word is in its place
def after(cls: Lex.Class, ch: Char, rd: Read) -> Read:
  match rd:
    case Read{Lex.Idle{}, _, top, more}:
      between(cls, ch, top, more)
    case _:
      bad()

# a character in a bare word: one more of it, or the one that ends it
def in_word(cls: Lex.Class, ch: Char, buf: List<&2, Char>, top: Top, more: List<&2, Frame>) -> Read:
  match cls:
    case Lex.COther{}:
      Read{Lex.Word{}, ch <> buf, top, more}
    case other:
      after(other, ch, put.word(word(Lex.text(buf)), top, more))

# a character in a string: the quote that ends it, the backslash of an escape,
# a control character, or one more of it
def in_str(
  quote: Bool,
  back: Bool,
  ctrl: Bool,
  ch: Char,
  buf: List<&2, Char>,
  top: Top,
  more: List<&2, Frame>
) -> Read:
  match quote back ctrl:
    case True{} _ _:
      put.str(Lex.text(buf), top, more)
    case False{} True{} _:
      Read{Lex.Esc{}, buf, top, more}
    case False{} False{} True{}:
      bad()
    case False{} False{} False{}:
      Read{Lex.Str{}, ch <> buf, top, more}

# a character in an escape, as the lexer reads it; one may end the string
def in_esc(lx: Lex.Lex, top: Top, more: List<&2, Frame>) -> Read:
  match lx:
    case Lex.Lex{mode, buf, Nil{}}:
      Read{mode, buf, top, more}
    case Lex.Lex{_, _, Con{Lex.TStr{txt}, _}}:
      put.str(txt, top, more)
    case _:
      bad()

# one character
def feed(ch: Char, rd: Read) -> Read:
  match ch rd:
    case Chr{+cp} Read{Lex.Str{}, buf, top, more}:
      in_str(U32.is_eq(cp, 34), U32.is_eq(cp, 92), U32.is_lt(cp, 32), Chr{cp}, buf, top, more)
    case Chr{+cp} Read{Lex.Idle{}, _, top, more}:
      between(kind(cp), Chr{cp}, top, more)
    case Chr{+cp} Read{Lex.Word{}, buf, top, more}:
      in_word(kind(cp), Chr{cp}, buf, top, more)
    case ch Read{mode, buf, top, more}:
      in_esc(Lex.feed(ch, Lex.Lex{mode, buf, []}), top, more)

# the root, when nothing stayed open
def root(top: Top) -> Maybe<&2, V.Json>:
  match top:
    case Root{val}:
      Some{val}
    case _:
      None{}

# the value once the text is over. A word may end with it, nothing else open
def finish(rd: Read) -> Maybe<&2, V.Json>:
  match rd:
    case Read{Lex.Idle{}, _, top, _}:
      root(top)
    case _:
      None{}

def finish.word(rd: Read) -> Maybe<&2, V.Json>:
  match rd:
    case Read{Lex.Word{}, buf, top, more}:
      finish(put.word(word(Lex.text(buf)), top, more))
    case other:
      finish(other)

# every character, in order
def run(txt: String, rd: Read) -> Maybe<&2, V.Json>:
  match txt:
    case SNil{}:
      finish.word(rd)
    case SCon{ch, rest}:
      run(rest, feed(ch, rd))

# a text as a value, or none when it is not JSON
def parse(txt: String) -> Maybe<&2, V.Json>:
  run(txt, Read{Lex.Idle{}, [], Start{}, []})
