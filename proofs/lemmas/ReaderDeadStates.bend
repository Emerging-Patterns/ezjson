# one character into the reader is one character into the lexer, and the token
# it ends into the parser
import Base
import ../../src/value.bend as V
import ../../src/lex.bend as Lex
import ../../src/parse.bend as Parse
import ../../src/read.bend as Read
import ../../src/facts.bend as Facts
import ./ArrayLength.bend as M1
import ./LexemeOrder.bend as M2
import ./LexerErrorSticks.bend as M3

# a parser's state from which no value comes: an error, or an open array or
# object after a finished root
def dead(st: Parse.P) -> Bool:
  match st:
    case Parse.P{True{}, _, _}:
      True{}
    case Parse.P{False{}, None{}, _}:
      False{}
    case Parse.P{False{}, Some{_}, Nil{}}:
      False{}
    case Parse.P{False{}, Some{_}, Con{_, _}}:
      True{}

# the reader's state with these open
def live(mode: Lex.Mode, buf: List<&2, Char>, top: Read.Top, more: List<&2, Parse.Frame>) -> Read.Read:
  match mode:
    case Lex.Bad{}:
      Read.bad()
    case other:
      Read.Read{other, buf, top, more}

# the reader's state that a lexer's mode and buffer and a parser's state are
def seen(mode: Lex.Mode, buf: List<&2, Char>, st: Parse.P) -> Read.Read:
  match st:
    case Parse.P{True{}, _, _}:
      Read.bad()
    case Parse.P{False{}, None{}, Nil{}}:
      live(mode, buf, Read.Start{}, [])
    case Parse.P{False{}, None{}, Con{frame, more}}:
      live(mode, buf, Read.Open{frame}, more)
    case Parse.P{False{}, Some{val}, Nil{}}:
      live(mode, buf, Read.Root{val}, [])
    case Parse.P{False{}, Some{_}, Con{_, _}}:
      Read.bad()

# the parser before the first token
def from() -> Parse.P:
  Parse.P{False{}, None{}, Nil{}}

# the parser after the lexer's tokens, last first
def after(toks: List<&2, Lex.Tok>) -> Parse.P:
  Parse.run(List.reverse.go(&2, Lex.Tok, toks, []), from())

# the reader's state that a lexer's is
def view(lx: Lex.Lex) -> Read.Read:
  match lx:
    case Lex.Lex{mode, buf, toks}:
      seen(mode, buf, after(toks))

# a parser's state from which a value may come: nothing read, the root read, or
# an array or object open
type Good is Data:
  GStart{}
  GRoot{val: V.Json}
  GOpen{frame: Parse.Frame, more: List<&2, Parse.Frame>}

# that state, as the parser has it
def st_of(gd: Good) -> Parse.P:
  match gd:
    case GStart{}:
      Parse.P{False{}, None{}, Nil{}}
    case GRoot{val}:
      Parse.P{False{}, Some{val}, Nil{}}
    case GOpen{frame, more}:
      Parse.P{False{}, None{}, frame <> more}

# what is open in it, as the reader has it
def top_of(gd: Good) -> Read.Top:
  match gd:
    case GStart{}:
      Read.Start{}
    case GRoot{val}:
      Read.Root{val}
    case GOpen{frame, _}:
      Read.Open{frame}

# and what is open around that
def more_of(gd: Good) -> List<&2, Parse.Frame>:
  match gd:
    case GStart{}:
      []
    case GRoot{_}:
      []
    case GOpen{_, more}:
      more

# the reader sees a good state as it is
law seen_good:
  for mode: Lex.Mode
  for buf: List<&2, Char>
  for gd: Good
  {seen(mode, buf, st_of(gd)) == live(mode, buf, top_of(gd), more_of(gd)) : Read.Read}

def seen_good(_mode, _buf, gd):
  match gd:
    case GStart{}:
      {==}
    case GRoot{_val}:
      {==}
    case GOpen{_frame, _more}:
      {==}

# and a dead one as a rejected text
law seen_dead:
  for mode: Lex.Mode
  for buf: List<&2, Char>
  for st: Parse.P
  for h_d: {dead(st) == True{} : Bool}
  {seen(mode, buf, st) == Read.bad() : Read.Read}

def seen_dead(mode, buf, st, h_d):
  match st:
    case Parse.P{True{}, _root, _stack}:
      {==}
    case Parse.P{False{}, None{}, stack}:
      M2.no({seen(mode, buf, Parse.P{False{}, None{}, stack}) == Read.bad() : Read.Read}, h_d)
    case Parse.P{False{}, Some{val}, Nil{}}:
      M2.no({seen(mode, buf, Parse.P{False{}, Some{val}, Nil{}}) == Read.bad() : Read.Read}, h_d)
    case Parse.P{False{}, Some{_val}, Con{_frame, _more}}:
      {==}

# once the lexer has rejected the text, so has the reader
law seen_bad:
  for buf: List<&2, Char>
  for st: Parse.P
  {seen(Lex.Bad{}, buf, st) == Read.bad() : Read.Read}

def seen_bad(_buf, st):
  match st:
    case Parse.P{True{}, _root, _stack}:
      {==}
    case Parse.P{False{}, None{}, Nil{}}:
      {==}
    case Parse.P{False{}, None{}, Con{_frame, _more}}:
      {==}
    case Parse.P{False{}, Some{_val}, Nil{}}:
      {==}
    case Parse.P{False{}, Some{_val}, Con{_frame, _more}}:
      {==}

# running a reversal onto more tokens is running it, then those
law run_rev:
  for +toks: List<&2, Lex.Tok>
  for +acc: List<&2, Lex.Tok>
  for +st: Parse.P
  {Parse.run(List.reverse.go(&2, Lex.Tok, toks, acc), st) ==
    Parse.run(acc, Parse.run(List.reverse.go(&2, Lex.Tok, toks, []), st)) : Parse.P}

def run_rev(toks, acc, st):
  match toks:
    case Nil{}:
      {==}
    case +hd <> +tl:
      Equal.trans(Parse.P, Parse.run(List.reverse.go(&2, Lex.Tok, tl, hd <> acc), st),
        Parse.run(hd <> acc, Parse.run(List.reverse.go(&2, Lex.Tok, tl, []), st)),
        Parse.run(acc, Parse.run(List.reverse.go(&2, Lex.Tok, tl, [hd]), st)), run_rev(tl, hd <> acc, st),
        Equal.cong(Parse.P, Parse.P, zz => Parse.run(acc, zz),
          Parse.step(hd, Parse.run(List.reverse.go(&2, Lex.Tok, tl, []), st)),
          Parse.run(List.reverse.go(&2, Lex.Tok, tl, [hd]), st),
          Equal.sym(Parse.P, Parse.run(List.reverse.go(&2, Lex.Tok, tl, [hd]), st),
            Parse.step(hd, Parse.run(List.reverse.go(&2, Lex.Tok, tl, []), st)), run_rev(tl, [hd], st))))

# one more token is one more step
law after_push:
  for +tok: Lex.Tok
  for +toks: List<&2, Lex.Tok>
  {after(tok <> toks) == Parse.step(tok, after(toks)) : Parse.P}

def after_push(tok, toks):
  run_rev(toks, [tok], from())

# a value put after a finished root
law dead_put:
  for stack: List<&2, Parse.Frame>
  for root: V.Json
  for val: V.Json
  {dead(Parse.put(stack, Some{root}, val, False{})) == True{} : Bool}

def dead_put(stack, _root, _val):
  match stack:
    case Nil{}:
      {==}
    case Con{Parse.FArr{_items, Parse.SValue{}}, _more}:
      {==}
    case Con{Parse.FArr{_items, Parse.SComma{}}, _more}:
      {==}
    case Con{Parse.FArr{_items, Parse.SKey{}}, _more}:
      {==}
    case Con{Parse.FArr{_items, Parse.SColon{}}, _more}:
      {==}
    case Con{Parse.FObj{_pairs, _key, Parse.SValue{}}, _more}:
      {==}
    case Con{Parse.FObj{_pairs, _key, Parse.SComma{}}, _more}:
      {==}
    case Con{Parse.FObj{_pairs, _key, Parse.SKey{}}, _more}:
      {==}
    case Con{Parse.FObj{_pairs, _key, Parse.SColon{}}, _more}:
      {==}

# a `]` after a finished root, the innermost array's slot named
law dead_arr.at:
  for slot: Parse.Slot
  for items: V.Json
  for +more: List<&2, Parse.Frame>
  for +root: V.Json
  {dead(Parse.close_arr(Parse.FArr{items, slot} <> more, Some{root}, False{})) == True{} : Bool}

def dead_arr.at(slot, items, more, root):
  match slot:
    case Parse.SValue{}:
      match items:
        case V.JNull{}:
          {==}
        case V.JBool{_x1}:
          {==}
        case V.JNum{_x1}:
          {==}
        case V.JStr{_x1}:
          {==}
        case V.JArr{_x1}:
          {==}
        case V.JObj{_x1}:
          {==}
        case V.JNil{}:
          dead_put(more, root, V.JArr{V.JNil{}})
        case V.JCons{_x1, _x2}:
          {==}
        case V.JPair{_x1, _x2, _x3}:
          {==}
        case V.JSpan{_x1, _x2}:
          {==}
        case V.JBind{_x1, _x2, _x3, _x4}:
          {==}
    case Parse.SComma{}:
      +cells = items
      %Equal.sym(Parse.P, Parse.close_arr(Parse.FArr{cells, Parse.SComma{}} <> more, Some{root}, False{}),
        Parse.put(more, Some{root}, V.JArr{V.reverse(cells, V.JNil{})}, False{}),
        M2.close_arr_comma(cells, more, Some{root}, False{})) : {dead(_) == True{} : Bool}
      dead_put(more, root, V.JArr{V.reverse(cells, V.JNil{})})
    case Parse.SKey{}:
      match items:
        case V.JNull{}:
          {==}
        case V.JBool{_x1}:
          {==}
        case V.JNum{_x1}:
          {==}
        case V.JStr{_x1}:
          {==}
        case V.JArr{_x1}:
          {==}
        case V.JObj{_x1}:
          {==}
        case V.JNil{}:
          {==}
        case V.JCons{_x1, _x2}:
          {==}
        case V.JPair{_x1, _x2, _x3}:
          {==}
        case V.JSpan{_x1, _x2}:
          {==}
        case V.JBind{_x1, _x2, _x3, _x4}:
          {==}
    case Parse.SColon{}:
      match items:
        case V.JNull{}:
          {==}
        case V.JBool{_x1}:
          {==}
        case V.JNum{_x1}:
          {==}
        case V.JStr{_x1}:
          {==}
        case V.JArr{_x1}:
          {==}
        case V.JObj{_x1}:
          {==}
        case V.JNil{}:
          {==}
        case V.JCons{_x1, _x2}:
          {==}
        case V.JPair{_x1, _x2, _x3}:
          {==}
        case V.JSpan{_x1, _x2}:
          {==}
        case V.JBind{_x1, _x2, _x3, _x4}:
          {==}

# a `]` after a finished root
law dead_arr:
  for stack: List<&2, Parse.Frame>
  for +root: V.Json
  {dead(Parse.close_arr(stack, Some{root}, False{})) == True{} : Bool}

def dead_arr(stack, root):
  match stack:
    case Nil{}:
      {==}
    case Con{Parse.FArr{items, slot}, +more}:
      dead_arr.at(slot, items, more, root)
    case Con{Parse.FObj{_pairs, _key, _slot}, _more}:
      {==}

# a `}` after a finished root, the innermost object's slot named
law dead_obj.at:
  for slot: Parse.Slot
  for pairs: V.Json
  for +key: String
  for +more: List<&2, Parse.Frame>
  for +root: V.Json
  {dead(Parse.close_obj(Parse.FObj{pairs, key, slot} <> more, Some{root}, False{})) == True{} : Bool}

def dead_obj.at(slot, pairs, key, more, root):
  match slot:
    case Parse.SKey{}:
      match pairs:
        case V.JNull{}:
          {==}
        case V.JBool{_x1}:
          {==}
        case V.JNum{_x1}:
          {==}
        case V.JStr{_x1}:
          {==}
        case V.JArr{_x1}:
          {==}
        case V.JObj{_x1}:
          {==}
        case V.JNil{}:
          dead_put(more, root, V.JObj{V.JNil{}})
        case V.JCons{_x1, _x2}:
          {==}
        case V.JPair{_x1, _x2, _x3}:
          {==}
        case V.JSpan{_x1, _x2}:
          {==}
        case V.JBind{_x1, _x2, _x3, _x4}:
          {==}
    case Parse.SComma{}:
      +cells = pairs
      %Equal.sym(Parse.P, Parse.close_obj(Parse.FObj{cells, key, Parse.SComma{}} <> more, Some{root}, False{}),
        Parse.put(more, Some{root}, V.JObj{V.reverse(cells, V.JNil{})}, False{}),
        M2.close_obj_comma(cells, key, more, Some{root}, False{})) : {dead(_) == True{} : Bool}
      dead_put(more, root, V.JObj{V.reverse(cells, V.JNil{})})
    case Parse.SValue{}:
      match pairs:
        case V.JNull{}:
          {==}
        case V.JBool{_x1}:
          {==}
        case V.JNum{_x1}:
          {==}
        case V.JStr{_x1}:
          {==}
        case V.JArr{_x1}:
          {==}
        case V.JObj{_x1}:
          {==}
        case V.JNil{}:
          {==}
        case V.JCons{_x1, _x2}:
          {==}
        case V.JPair{_x1, _x2, _x3}:
          {==}
        case V.JSpan{_x1, _x2}:
          {==}
        case V.JBind{_x1, _x2, _x3, _x4}:
          {==}
    case Parse.SColon{}:
      match pairs:
        case V.JNull{}:
          {==}
        case V.JBool{_x1}:
          {==}
        case V.JNum{_x1}:
          {==}
        case V.JStr{_x1}:
          {==}
        case V.JArr{_x1}:
          {==}
        case V.JObj{_x1}:
          {==}
        case V.JNil{}:
          {==}
        case V.JCons{_x1, _x2}:
          {==}
        case V.JPair{_x1, _x2, _x3}:
          {==}
        case V.JSpan{_x1, _x2}:
          {==}
        case V.JBind{_x1, _x2, _x3, _x4}:
          {==}

# a `}` after a finished root
law dead_obj:
  for stack: List<&2, Parse.Frame>
  for +root: V.Json
  {dead(Parse.close_obj(stack, Some{root}, False{})) == True{} : Bool}

def dead_obj(stack, root):
  match stack:
    case Nil{}:
      {==}
    case Con{Parse.FArr{_items, _slot}, _more}:
      {==}
    case Con{Parse.FObj{pairs, +key, slot}, +more}:
      dead_obj.at(slot, pairs, key, more, root)

# a `:` after a finished root
law dead_colon:
  for stack: List<&2, Parse.Frame>
  for root: V.Json
  for +frame: Parse.Frame
  {dead(Parse.step.colon(frame <> stack, Some{root}, False{})) == True{} : Bool}

def dead_colon(_stack, _root, frame):
  match frame:
    case Parse.FArr{_items, Parse.SValue{}}:
      {==}
    case Parse.FArr{_items, Parse.SComma{}}:
      {==}
    case Parse.FArr{_items, Parse.SKey{}}:
      {==}
    case Parse.FArr{_items, Parse.SColon{}}:
      {==}
    case Parse.FObj{_pairs, _key, Parse.SValue{}}:
      {==}
    case Parse.FObj{_pairs, _key, Parse.SComma{}}:
      {==}
    case Parse.FObj{_pairs, _key, Parse.SKey{}}:
      {==}
    case Parse.FObj{_pairs, _key, Parse.SColon{}}:
      {==}

# a `,` after a finished root
law dead_comma:
  for stack: List<&2, Parse.Frame>
  for root: V.Json
  for +frame: Parse.Frame
  {dead(Parse.step.comma(frame <> stack, Some{root}, False{})) == True{} : Bool}

def dead_comma(_stack, _root, frame):
  match frame:
    case Parse.FArr{_items, Parse.SValue{}}:
      {==}
    case Parse.FArr{_items, Parse.SComma{}}:
      {==}
    case Parse.FArr{_items, Parse.SKey{}}:
      {==}
    case Parse.FArr{_items, Parse.SColon{}}:
      {==}
    case Parse.FObj{_pairs, _key, Parse.SValue{}}:
      {==}
    case Parse.FObj{_pairs, _key, Parse.SComma{}}:
      {==}
    case Parse.FObj{_pairs, _key, Parse.SKey{}}:
      {==}
    case Parse.FObj{_pairs, _key, Parse.SColon{}}:
      {==}

# a string after a finished root
law dead_str:
  for stack: List<&2, Parse.Frame>
  for root: V.Json
  for +key: String
  for +frame: Parse.Frame
  {dead(Parse.put.str(frame <> stack, Some{root}, key, False{})) == True{} : Bool}

def dead_str(_stack, _root, _key, frame):
  match frame:
    case Parse.FArr{_items, Parse.SValue{}}:
      {==}
    case Parse.FArr{_items, Parse.SComma{}}:
      {==}
    case Parse.FArr{_items, Parse.SKey{}}:
      {==}
    case Parse.FArr{_items, Parse.SColon{}}:
      {==}
    case Parse.FObj{_pairs, _key, Parse.SValue{}}:
      {==}
    case Parse.FObj{_pairs, _key, Parse.SComma{}}:
      {==}
    case Parse.FObj{_pairs, _key, Parse.SKey{}}:
      {==}
    case Parse.FObj{_pairs, _key, Parse.SColon{}}:
      {==}

# an array opened after a finished root
law dead_open_arr:
  for stack: List<&2, Parse.Frame>
  for root: V.Json
  for ok: Bool
  {dead(Parse.step.open_arr.go(False{}, Some{root}, stack, ok)) == True{} : Bool}

def dead_open_arr(_stack, _root, ok):
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

# an object opened after a finished root
law dead_open_obj:
  for stack: List<&2, Parse.Frame>
  for root: V.Json
  for ok: Bool
  {dead(Parse.step.open_obj.go(False{}, Some{root}, stack, ok)) == True{} : Bool}

def dead_open_obj(_stack, _root, ok):
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

# a word after a finished root
law dead_word:
  for +stack: List<&2, Parse.Frame>
  for +root: V.Json
  for +raw: String
  for ok: Bool
  {dead(Parse.step.word.go(raw, Parse.P{False{}, Some{root}, stack}, ok)) == True{} : Bool}

def dead_word(stack, root, raw, ok):
  match ok:
    case True{}:
      dead_put(stack, root, Parse.word(raw))
    case False{}:
      {==}

# an error is dead
law bad_dead:
  for st: Parse.P
  for h_b: {M3.pbad(st) == True{} : Bool}
  {dead(st) == True{} : Bool}

def bad_dead(st, h_b):
  match st:
    case Parse.P{True{}, _root, _stack}:
      {==}
    case Parse.P{False{}, root, stack}:
      M2.no({dead(Parse.P{False{}, root, stack}) == True{} : Bool}, h_b)

# a token after a finished root, with an array or object open
law dead_token:
  for +tok: Lex.Tok
  for +root: V.Json
  for +frame: Parse.Frame
  for +more: List<&2, Parse.Frame>
  {dead(Parse.step(tok, Parse.P{False{}, Some{root}, frame <> more})) == True{} : Bool}

def dead_token(tok, root, frame, more):
  match tok:
    case Lex.TOpenArr{}:
      dead_open_arr(frame <> more, root, Parse.step.ready(frame <> more, Some{root}))
    case Lex.TCloseArr{}:
      dead_arr(frame <> more, root)
    case Lex.TOpenObj{}:
      dead_open_obj(frame <> more, root, Parse.step.ready(frame <> more, Some{root}))
    case Lex.TCloseObj{}:
      dead_obj(frame <> more, root)
    case Lex.TColon{}:
      dead_colon(more, root, frame)
    case Lex.TComma{}:
      dead_comma(more, root, frame)
    case Lex.TStr{txt}:
      dead_str(more, root, txt, frame)
    case Lex.TWord{+raw}:
      dead_word(frame <> more, root, raw, Parse.word.ok(raw))
    case Lex.TBad{}:
      {==}

# dead stays dead
law dead_step:
  for +tok: Lex.Tok
  for +st: Parse.P
  for h_d: {dead(st) == True{} : Bool}
  {dead(Parse.step(tok, st)) == True{} : Bool}

def dead_step(tok, st, h_d):
  match st:
    case Parse.P{True{}, +root, +stack}:
      bad_dead(Parse.step(tok, Parse.P{True{}, root, stack}), M3.step_bad(tok, Parse.P{True{}, root, stack}, {==}))
    case Parse.P{False{}, None{}, +stack}:
      M2.no({dead(Parse.step(tok, Parse.P{False{}, None{}, stack})) == True{} : Bool}, h_d)
    case Parse.P{False{}, Some{+root}, Nil{}}:
      M2.no({dead(Parse.step(tok, Parse.P{False{}, Some{root}, Nil{}})) == True{} : Bool}, h_d)
    case Parse.P{False{}, Some{+root}, Con{+frame, +more}}:
      dead_token(tok, root, frame, more)

# and gives no value
law dead_finish:
  for st: Parse.P
  for h_d: {dead(st) == True{} : Bool}
  {Parse.finish(st) == None{} : Maybe<&2, V.Json>}

def dead_finish(st, h_d):
  match st:
    case Parse.P{True{}, _root, _stack}:
      {==}
    case Parse.P{False{}, None{}, stack}:
      M2.no({Parse.finish(Parse.P{False{}, None{}, stack}) == None{} : Maybe<&2, V.Json>}, h_d)
    case Parse.P{False{}, Some{root}, Nil{}}:
      M2.no({Parse.finish(Parse.P{False{}, Some{root}, Nil{}}) == None{} : Maybe<&2, V.Json>}, h_d)
    case Parse.P{False{}, Some{_root}, Con{_frame, _more}}:
      {==}

# with more tokens too
law dead_more:
  for +new: List<&2, Lex.Tok>
  for +toks: List<&2, Lex.Tok>
  for +h_d: {dead(after(toks)) == True{} : Bool}
  {dead(after(List.append(&2, Lex.Tok, new, toks))) == True{} : Bool}

def dead_more(new, toks, h_d):
  match new:
    case Nil{}:
      h_d
    case +hd <> +tl:
      +rest = List.append(&2, Lex.Tok, tl, toks)
      %Equal.sym(Parse.P, after(hd <> rest), Parse.step(hd, after(rest)), after_push(hd, rest)) :
        {dead(_) == True{} : Bool}
      dead_step(hd, after(rest), dead_more(tl, toks, h_d))
