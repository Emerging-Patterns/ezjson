# the reader's state after a character is the lexer's and the parser's after it
import Base
import ../../src/value.bend as V
import ../../src/lex.bend as Lex
import ../../src/parse.bend as Parse
import ../../src/read.bend as Read
import ../../src/facts.bend as Facts
import ./CharacterClasses.bend as M5
import ./LexemeOrder.bend as M2
import ./LexerAddsTokens.bend as M4
import ./ReaderDeadStates.bend as M1
import ./StringTokens.bend as M6
import ./WellFormedCells.bend as M7

# the parser with one more value
def put_in(st: Parse.P, val: V.Json) -> Parse.P:
  match st:
    case Parse.P{bad, root, stack}:
      Parse.put(stack, root, val, bad)

# a value lands where the parser puts it
law put_seen:
  for gd: M1.Good
  for val: V.Json
  {Read.put(val, M1.top_of(gd), M1.more_of(gd)) == M1.seen(Lex.Idle{}, [], put_in(M1.st_of(gd), val)) : Read.Read}

def put_seen(gd, _val):
  match gd:
    case M1.GStart{}:
      {==}
    case M1.GRoot{_val}:
      {==}
    case M1.GOpen{Parse.FArr{_items, Parse.SValue{}}, _more}:
      {==}
    case M1.GOpen{Parse.FArr{_items, Parse.SComma{}}, _more}:
      {==}
    case M1.GOpen{Parse.FArr{_items, Parse.SKey{}}, _more}:
      {==}
    case M1.GOpen{Parse.FArr{_items, Parse.SColon{}}, _more}:
      {==}
    case M1.GOpen{Parse.FObj{_pairs, _key, Parse.SValue{}}, _more}:
      {==}
    case M1.GOpen{Parse.FObj{_pairs, _key, Parse.SComma{}}, _more}:
      {==}
    case M1.GOpen{Parse.FObj{_pairs, _key, Parse.SKey{}}, _more}:
      {==}
    case M1.GOpen{Parse.FObj{_pairs, _key, Parse.SColon{}}, _more}:
      {==}

# and so does a closed one
law closed_seen:
  for more: List<&2, Parse.Frame>
  for val: V.Json
  {Read.put.closed(val, more) == M1.seen(Lex.Idle{}, [], Parse.put(more, None{}, val, False{})) : Read.Read}

def closed_seen(more, val):
  match more:
    case Nil{}:
      {==}
    case Con{frame, rest}:
      put_seen(M1.GOpen{frame, rest}, val)

# a string lands where the parser puts it
law str_seen:
  for +gd: M1.Good
  for +txt: String
  {Read.put.str(txt, M1.top_of(gd), M1.more_of(gd)) == M1.seen(Lex.Idle{}, [], Parse.step(Lex.TStr{txt},
    M1.st_of(gd))) : Read.Read}

def str_seen(gd, txt):
  match gd:
    case M1.GStart{}:
      {==}
    case M1.GRoot{_val}:
      {==}
    case M1.GOpen{Parse.FArr{_items, Parse.SValue{}}, _more}:
      {==}
    case M1.GOpen{Parse.FArr{_items, Parse.SComma{}}, _more}:
      {==}
    case M1.GOpen{Parse.FArr{_items, Parse.SKey{}}, _more}:
      {==}
    case M1.GOpen{Parse.FArr{_items, Parse.SColon{}}, _more}:
      {==}
    case M1.GOpen{Parse.FObj{_pairs, _key, Parse.SValue{}}, _more}:
      {==}
    case M1.GOpen{Parse.FObj{_pairs, _key, Parse.SComma{}}, _more}:
      {==}
    case M1.GOpen{Parse.FObj{_pairs, _key, Parse.SKey{}}, _more}:
      {==}
    case M1.GOpen{Parse.FObj{_pairs, _key, Parse.SColon{}}, _more}:
      {==}

# a `[` opens what the parser opens
law open_arr_seen:
  for gd: M1.Good
  {Read.punct(Lex.TOpenArr{}, M1.top_of(gd), M1.more_of(gd)) == M1.seen(Lex.Idle{}, [], Parse.step(Lex.TOpenArr{},
    M1.st_of(gd))) : Read.Read}

def open_arr_seen(gd):
  match gd:
    case M1.GStart{}:
      {==}
    case M1.GRoot{_val}:
      {==}
    case M1.GOpen{Parse.FArr{_items, Parse.SValue{}}, _more}:
      {==}
    case M1.GOpen{Parse.FArr{_items, Parse.SComma{}}, _more}:
      {==}
    case M1.GOpen{Parse.FArr{_items, Parse.SKey{}}, _more}:
      {==}
    case M1.GOpen{Parse.FArr{_items, Parse.SColon{}}, _more}:
      {==}
    case M1.GOpen{Parse.FObj{_pairs, _key, Parse.SValue{}}, _more}:
      {==}
    case M1.GOpen{Parse.FObj{_pairs, _key, Parse.SComma{}}, _more}:
      {==}
    case M1.GOpen{Parse.FObj{_pairs, _key, Parse.SKey{}}, _more}:
      {==}
    case M1.GOpen{Parse.FObj{_pairs, _key, Parse.SColon{}}, _more}:
      {==}

# a `{` too
law open_obj_seen:
  for gd: M1.Good
  {Read.punct(Lex.TOpenObj{}, M1.top_of(gd), M1.more_of(gd)) == M1.seen(Lex.Idle{}, [], Parse.step(Lex.TOpenObj{},
    M1.st_of(gd))) : Read.Read}

def open_obj_seen(gd):
  match gd:
    case M1.GStart{}:
      {==}
    case M1.GRoot{_val}:
      {==}
    case M1.GOpen{Parse.FArr{_items, Parse.SValue{}}, _more}:
      {==}
    case M1.GOpen{Parse.FArr{_items, Parse.SComma{}}, _more}:
      {==}
    case M1.GOpen{Parse.FArr{_items, Parse.SKey{}}, _more}:
      {==}
    case M1.GOpen{Parse.FArr{_items, Parse.SColon{}}, _more}:
      {==}
    case M1.GOpen{Parse.FObj{_pairs, _key, Parse.SValue{}}, _more}:
      {==}
    case M1.GOpen{Parse.FObj{_pairs, _key, Parse.SComma{}}, _more}:
      {==}
    case M1.GOpen{Parse.FObj{_pairs, _key, Parse.SKey{}}, _more}:
      {==}
    case M1.GOpen{Parse.FObj{_pairs, _key, Parse.SColon{}}, _more}:
      {==}

# a `:` moves an object on as the parser does
law colon_seen:
  for gd: M1.Good
  {Read.punct(Lex.TColon{}, M1.top_of(gd), M1.more_of(gd)) == M1.seen(Lex.Idle{}, [], Parse.step(Lex.TColon{},
    M1.st_of(gd))) : Read.Read}

def colon_seen(gd):
  match gd:
    case M1.GStart{}:
      {==}
    case M1.GRoot{_val}:
      {==}
    case M1.GOpen{Parse.FArr{_items, Parse.SValue{}}, _more}:
      {==}
    case M1.GOpen{Parse.FArr{_items, Parse.SComma{}}, _more}:
      {==}
    case M1.GOpen{Parse.FArr{_items, Parse.SKey{}}, _more}:
      {==}
    case M1.GOpen{Parse.FArr{_items, Parse.SColon{}}, _more}:
      {==}
    case M1.GOpen{Parse.FObj{_pairs, _key, Parse.SValue{}}, _more}:
      {==}
    case M1.GOpen{Parse.FObj{_pairs, _key, Parse.SComma{}}, _more}:
      {==}
    case M1.GOpen{Parse.FObj{_pairs, _key, Parse.SKey{}}, _more}:
      {==}
    case M1.GOpen{Parse.FObj{_pairs, _key, Parse.SColon{}}, _more}:
      {==}

# a `,` moves on as the parser does
law comma_seen:
  for gd: M1.Good
  {Read.punct(Lex.TComma{}, M1.top_of(gd), M1.more_of(gd)) == M1.seen(Lex.Idle{}, [], Parse.step(Lex.TComma{},
    M1.st_of(gd))) : Read.Read}

def comma_seen(gd):
  match gd:
    case M1.GStart{}:
      {==}
    case M1.GRoot{_val}:
      {==}
    case M1.GOpen{Parse.FArr{_items, Parse.SValue{}}, _more}:
      {==}
    case M1.GOpen{Parse.FArr{_items, Parse.SComma{}}, _more}:
      {==}
    case M1.GOpen{Parse.FArr{_items, Parse.SKey{}}, _more}:
      {==}
    case M1.GOpen{Parse.FArr{_items, Parse.SColon{}}, _more}:
      {==}
    case M1.GOpen{Parse.FObj{_pairs, _key, Parse.SValue{}}, _more}:
      {==}
    case M1.GOpen{Parse.FObj{_pairs, _key, Parse.SComma{}}, _more}:
      {==}
    case M1.GOpen{Parse.FObj{_pairs, _key, Parse.SKey{}}, _more}:
      {==}
    case M1.GOpen{Parse.FObj{_pairs, _key, Parse.SColon{}}, _more}:
      {==}

# a `]` after a value, whatever the values
law close_arr_comma:
  for +items: V.Json
  for +more: List<&2, Parse.Frame>
  {Read.close.arr(Read.Open{Parse.FArr{items, Parse.SComma{}}}, more) == Read.put.closed(V.JArr{V.reverse(items,
    V.JNil{})}, more) : Read.Read}

def close_arr_comma(items, _more):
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

# a `]` in an open array, its slot named
law close_arr_at:
  for slot: Parse.Slot
  for items: V.Json
  for +more: List<&2, Parse.Frame>
  {Read.close.arr(Read.Open{Parse.FArr{items, slot}}, more) == M1.seen(Lex.Idle{}, [],
    Parse.close_arr(Parse.FArr{items, slot} <> more, None{}, False{})) : Read.Read}

def close_arr_at(slot, items, more):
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
          closed_seen(more, V.JArr{V.JNil{}})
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
      %Equal.sym(Parse.P, Parse.close_arr(Parse.FArr{cells, Parse.SComma{}} <> more, None{}, False{}),
        Parse.put(more, None{}, V.JArr{V.reverse(cells, V.JNil{})}, False{}),
        M2.close_arr_comma(cells, more, None{},
          False{})) : {Read.close.arr(Read.Open{Parse.FArr{cells, Parse.SComma{}}},
          more) == M1.seen(Lex.Idle{}, [], _) : Read.Read}
      %Equal.sym(Read.Read, Read.close.arr(Read.Open{Parse.FArr{cells, Parse.SComma{}}}, more),
        Read.put.closed(V.JArr{V.reverse(cells, V.JNil{})}, more), close_arr_comma(cells, more)) :
          {_ == M1.seen(Lex.Idle{}, [], Parse.put(more, None{}, V.JArr{V.reverse(cells, V.JNil{})},
            False{})) : Read.Read}
      closed_seen(more, V.JArr{V.reverse(cells, V.JNil{})})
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

# a `]` closes what the parser closes
law close_arr_seen:
  for gd: M1.Good
  {Read.punct(Lex.TCloseArr{}, M1.top_of(gd), M1.more_of(gd)) == M1.seen(Lex.Idle{}, [], Parse.step(Lex.TCloseArr{},
    M1.st_of(gd))) : Read.Read}

def close_arr_seen(gd):
  match gd:
    case M1.GStart{}:
      {==}
    case M1.GRoot{_val}:
      {==}
    case M1.GOpen{Parse.FArr{items, slot}, +more}:
      close_arr_at(slot, items, more)
    case M1.GOpen{Parse.FObj{_pairs, _key, _slot}, _more}:
      {==}

# a `}` after a value, whatever the values
law close_obj_comma:
  for +pairs: V.Json
  for +key: String
  for +more: List<&2, Parse.Frame>
  {Read.close.obj(Read.Open{Parse.FObj{pairs, key, Parse.SComma{}}}, more) == Read.put.closed(V.JObj{V.reverse(pairs,
    V.JNil{})}, more) : Read.Read}

def close_obj_comma(pairs, _key, _more):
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

# a `}` in an open object, its slot named
law close_obj_at:
  for slot: Parse.Slot
  for pairs: V.Json
  for +key: String
  for +more: List<&2, Parse.Frame>
  {Read.close.obj(Read.Open{Parse.FObj{pairs, key, slot}}, more) == M1.seen(Lex.Idle{}, [],
    Parse.close_obj(Parse.FObj{pairs, key, slot} <> more, None{}, False{})) : Read.Read}

def close_obj_at(slot, pairs, key, more):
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
          closed_seen(more, V.JObj{V.JNil{}})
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
      %Equal.sym(Parse.P, Parse.close_obj(Parse.FObj{cells, key, Parse.SComma{}} <> more, None{}, False{}),
        Parse.put(more, None{}, V.JObj{V.reverse(cells, V.JNil{})}, False{}),
        M2.close_obj_comma(cells, key, more, None{},
          False{})) : {Read.close.obj(Read.Open{Parse.FObj{cells, key, Parse.SComma{}}},
          more) == M1.seen(Lex.Idle{}, [], _) : Read.Read}
      %Equal.sym(Read.Read, Read.close.obj(Read.Open{Parse.FObj{cells, key, Parse.SComma{}}}, more),
        Read.put.closed(V.JObj{V.reverse(cells, V.JNil{})}, more), close_obj_comma(cells, key, more)) :
          {_ == M1.seen(Lex.Idle{}, [], Parse.put(more, None{}, V.JObj{V.reverse(cells, V.JNil{})},
            False{})) : Read.Read}
      closed_seen(more, V.JObj{V.reverse(cells, V.JNil{})})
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

# a `}` closes what the parser closes
law close_obj_seen:
  for gd: M1.Good
  {Read.punct(Lex.TCloseObj{}, M1.top_of(gd), M1.more_of(gd)) == M1.seen(Lex.Idle{}, [], Parse.step(Lex.TCloseObj{},
    M1.st_of(gd))) : Read.Read}

def close_obj_seen(gd):
  match gd:
    case M1.GStart{}:
      {==}
    case M1.GRoot{_val}:
      {==}
    case M1.GOpen{Parse.FArr{_items, _slot}, _more}:
      {==}
    case M1.GOpen{Parse.FObj{pairs, +key, slot}, +more}:
      close_obj_at(slot, pairs, key, more)

# a class that is no bracket, comma or colon, or one of these
def plain(cls: Lex.Class) -> Bool:
  match cls:
    case Lex.CPunct{Lex.TStr{_}}:
      False{}
    case Lex.CPunct{Lex.TWord{_}}:
      False{}
    case Lex.CPunct{Lex.TBad{}}:
      False{}
    case _:
      True{}

# a bracket, a comma or a colon does what it does to the parser
law punct_seen:
  for tok: Lex.Tok
  for h_t: {plain(Lex.CPunct{tok}) == True{} : Bool}
  for +gd: M1.Good
  {Read.punct(tok, M1.top_of(gd), M1.more_of(gd)) == M1.seen(Lex.Idle{}, [], Parse.step(tok, M1.st_of(gd))) :
    Read.Read}

def punct_seen(tok, h_t, gd):
  match tok:
    case Lex.TOpenArr{}:
      open_arr_seen(gd)
    case Lex.TCloseArr{}:
      close_arr_seen(gd)
    case Lex.TOpenObj{}:
      open_obj_seen(gd)
    case Lex.TCloseObj{}:
      close_obj_seen(gd)
    case Lex.TColon{}:
      colon_seen(gd)
    case Lex.TComma{}:
      comma_seen(gd)
    case Lex.TStr{+txt}:
      M2.no({Read.punct(Lex.TStr{txt}, M1.top_of(gd), M1.more_of(gd)) ==
        M1.seen(Lex.Idle{}, [], Parse.step(Lex.TStr{txt},
        M1.st_of(gd))) : Read.Read}, h_t)
    case Lex.TWord{+raw}:
      M2.no({Read.punct(Lex.TWord{raw}, M1.top_of(gd), M1.more_of(gd)) ==
        M1.seen(Lex.Idle{}, [], Parse.step(Lex.TWord{raw},
        M1.st_of(gd))) : Read.Read}, h_t)
    case Lex.TBad{}:
      M2.no({Read.punct(Lex.TBad{}, M1.top_of(gd), M1.more_of(gd)) == M1.seen(Lex.Idle{}, [], Parse.step(Lex.TBad{},
        M1.st_of(gd))) : Read.Read}, h_t)

# the state after a character between tokens
def next(cls: Lex.Class, ch: Char, st: Parse.P) -> Read.Read:
  match cls:
    case Lex.CPunct{tok}:
      M1.seen(Lex.Idle{}, [], Parse.step(tok, st))
    case Lex.CQuote{}:
      M1.seen(Lex.Str{}, [], st)
    case Lex.CBack{}:
      Read.bad()
    case Lex.CSpace{}:
      M1.seen(Lex.Idle{}, [], st)
    case Lex.COther{}:
      M1.seen(Lex.Word{}, [ch], st)

# a character between tokens, in a good state
law between_seen:
  for cls: Lex.Class
  for h_c: {plain(cls) == True{} : Bool}
  for ch: Char
  for +gd: M1.Good
  {Read.between(cls, ch, M1.top_of(gd), M1.more_of(gd)) == next(cls, ch, M1.st_of(gd)) : Read.Read}

def between_seen(cls, h_c, ch, gd):
  match cls:
    case Lex.CPunct{tok}:
      punct_seen(tok, h_c, gd)
    case Lex.CQuote{}:
      Equal.sym(Read.Read, M1.seen(Lex.Str{}, [], M1.st_of(gd)), M1.live(Lex.Str{}, [], M1.top_of(gd), M1.more_of(gd)),
        M1.seen_good(Lex.Str{}, [], gd))
    case Lex.CBack{}:
      {==}
    case Lex.CSpace{}:
      Equal.sym(Read.Read, M1.seen(Lex.Idle{}, [], M1.st_of(gd)), M1.live(Lex.Idle{}, [], M1.top_of(gd),
        M1.more_of(gd)), M1.seen_good(Lex.Idle{}, [], gd))
    case Lex.COther{}:
      Equal.sym(Read.Read, M1.seen(Lex.Word{}, [ch], M1.st_of(gd)), M1.live(Lex.Word{}, [ch], M1.top_of(gd),
        M1.more_of(gd)), M1.seen_good(Lex.Word{}, [ch], gd))

# a character between tokens, in a dead state
law next_dead:
  for cls: Lex.Class
  for ch: Char
  for +st: Parse.P
  for h_d: {M1.dead(st) == True{} : Bool}
  {next(cls, ch, st) == Read.bad() : Read.Read}

def next_dead(cls, ch, st, h_d):
  match cls:
    case Lex.CPunct{+tok}:
      M1.seen_dead(Lex.Idle{}, [], Parse.step(tok, st), M1.dead_step(tok, st, h_d))
    case Lex.CQuote{}:
      M1.seen_dead(Lex.Str{}, [], st, h_d)
    case Lex.CBack{}:
      {==}
    case Lex.CSpace{}:
      M1.seen_dead(Lex.Idle{}, [], st, h_d)
    case Lex.COther{}:
      M1.seen_dead(Lex.Word{}, [ch], st, h_d)

# and in any
law after_seen:
  for cls: Lex.Class
  for h_c: {plain(cls) == True{} : Bool}
  for ch: Char
  for st: Parse.P
  {Read.after(cls, ch, M1.seen(Lex.Idle{}, [], st)) == next(cls, ch, st) : Read.Read}

def after_seen(cls, h_c, ch, st):
  match st:
    case Parse.P{True{}, +root, +stack}:
      Equal.sym(Read.Read, next(cls, ch, Parse.P{True{}, root, stack}), Read.bad(), next_dead(cls, ch,
        Parse.P{True{}, root, stack}, {==}))
    case Parse.P{False{}, None{}, Nil{}}:
      between_seen(cls, h_c, ch, M1.GStart{})
    case Parse.P{False{}, None{}, Con{+frame, +more}}:
      between_seen(cls, h_c, ch, M1.GOpen{frame, more})
    case Parse.P{False{}, Some{+val}, Nil{}}:
      between_seen(cls, h_c, ch, M1.GRoot{val})
    case Parse.P{False{}, Some{+val}, Con{+frame, +more}}:
      Equal.sym(Read.Read, next(cls, ch, Parse.P{False{}, Some{val}, frame <> more}), Read.bad(), next_dead(cls, ch,
        Parse.P{False{}, Some{val}, frame <> more}, {==}))
