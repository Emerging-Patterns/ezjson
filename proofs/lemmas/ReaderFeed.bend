# one character into the reader, in whatever state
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
import ./ReaderSteps.bend as M3
import ./StringTokens.bend as M6
import ./WellFormedCells.bend as M7
import ../../src/facts/words.bend as Words

# a character that is no bracket, comma or colon, the comparisons named
law kind_other:
  for quote: Bool
  for back: Bool
  for space: Bool
  for feed: Bool
  for ret: Bool
  for tab: Bool
  {Read.kind.other(quote, back, space, feed, ret, tab) ==
    Bool.pick(Lex.Class, quote, Lex.CQuote{},
    Bool.pick(Lex.Class, back, Lex.CBack{},
    Bool.pick(Lex.Class, space, Lex.CSpace{},
    Bool.pick(Lex.Class, feed, Lex.CSpace{},
    Bool.pick(Lex.Class, ret, Lex.CSpace{},
    Bool.pick(Lex.Class, tab, Lex.CSpace{},
    Lex.COther{})))))) : Lex.Class}

def kind_other(quote, back, space, feed, ret, tab):
  match quote back space feed ret tab:
    case True{} _v0 _v1 _v2 _v3 _v4:
      {==}
    case False{} True{} _v0 _v1 _v2 _v3:
      {==}
    case False{} False{} True{} _v0 _v1 _v2:
      {==}
    case False{} False{} False{} True{} _v0 _v1:
      {==}
    case False{} False{} False{} False{} True{} _v0:
      {==}
    case False{} False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{} False{} False{}:
      {==}

# the reader's class of a character is the lexer's, the comparisons named
law kind_at:
  for arr: Bool
  for arr_end: Bool
  for obj: Bool
  for obj_end: Bool
  for colon: Bool
  for comma: Bool
  for other: Lex.Class
  {Read.kind.at(arr, arr_end, obj, obj_end, colon, comma, other) ==
    Bool.pick(Lex.Class, arr, Lex.CPunct{Lex.TOpenArr{}},
    Bool.pick(Lex.Class, arr_end, Lex.CPunct{Lex.TCloseArr{}},
    Bool.pick(Lex.Class, obj, Lex.CPunct{Lex.TOpenObj{}},
    Bool.pick(Lex.Class, obj_end, Lex.CPunct{Lex.TCloseObj{}},
    Bool.pick(Lex.Class, colon, Lex.CPunct{Lex.TColon{}},
    Bool.pick(Lex.Class, comma, Lex.CPunct{Lex.TComma{}},
    other)))))) : Lex.Class}

def kind_at(arr, arr_end, obj, obj_end, colon, comma, _other):
  match arr arr_end obj obj_end colon comma:
    case True{} _v0 _v1 _v2 _v3 _v4:
      {==}
    case False{} True{} _v0 _v1 _v2 _v3:
      {==}
    case False{} False{} True{} _v0 _v1 _v2:
      {==}
    case False{} False{} False{} True{} _v0 _v1:
      {==}
    case False{} False{} False{} False{} True{} _v0:
      {==}
    case False{} False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{} False{} False{}:
      {==}

# the reader's class of a character is the lexer's
law kind_same:
  for +cp: U32
  {Read.kind(cp) == Lex.classify(Chr{cp}) : Lex.Class}

def kind_same(cp):
  %kind_other(U32.is_eq(cp, 34), U32.is_eq(cp, 92), U32.is_eq(cp, 32), U32.is_eq(cp, 10), U32.is_eq(cp, 13),
    U32.is_eq(cp, 9)) : {Read.kind(cp) == Bool.pick(Lex.Class, U32.is_eq(cp, 91), Lex.CPunct{Lex.TOpenArr{}},
    Bool.pick(Lex.Class, U32.is_eq(cp, 93), Lex.CPunct{Lex.TCloseArr{}},
    Bool.pick(Lex.Class, U32.is_eq(cp, 123), Lex.CPunct{Lex.TOpenObj{}},
    Bool.pick(Lex.Class, U32.is_eq(cp, 125), Lex.CPunct{Lex.TCloseObj{}},
    Bool.pick(Lex.Class, U32.is_eq(cp, 58), Lex.CPunct{Lex.TColon{}},
    Bool.pick(Lex.Class, U32.is_eq(cp, 44), Lex.CPunct{Lex.TComma{}},
    _)))))) : Lex.Class}
  kind_at(U32.is_eq(cp, 91), U32.is_eq(cp, 93), U32.is_eq(cp, 123), U32.is_eq(cp, 125), U32.is_eq(cp, 58),
    U32.is_eq(cp, 44),
    Read.kind.other(U32.is_eq(cp, 34), U32.is_eq(cp, 92), U32.is_eq(cp, 32), U32.is_eq(cp, 10), U32.is_eq(cp, 13),
      U32.is_eq(cp, 9)))

# a character that is no bracket, comma or colon is plain, the comparisons named
law plain_other:
  for quote: Bool
  for back: Bool
  for space: Bool
  for feed: Bool
  for ret: Bool
  for tab: Bool
  {M3.plain(Read.kind.other(quote, back, space, feed, ret, tab)) == True{} : Bool}

def plain_other(quote, back, space, feed, ret, tab):
  match quote back space feed ret tab:
    case True{} _v0 _v1 _v2 _v3 _v4:
      {==}
    case False{} True{} _v0 _v1 _v2 _v3:
      {==}
    case False{} False{} True{} _v0 _v1 _v2:
      {==}
    case False{} False{} False{} True{} _v0 _v1:
      {==}
    case False{} False{} False{} False{} True{} _v0:
      {==}
    case False{} False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{} False{} False{}:
      {==}

# and so is one of those
law plain_at:
  for arr: Bool
  for arr_end: Bool
  for obj: Bool
  for obj_end: Bool
  for colon: Bool
  for comma: Bool
  for other: Lex.Class
  for h_o: {M3.plain(other) == True{} : Bool}
  {M3.plain(Read.kind.at(arr, arr_end, obj, obj_end, colon, comma, other)) == True{} : Bool}

def plain_at(arr, arr_end, obj, obj_end, colon, comma, _other, h_o):
  match arr arr_end obj obj_end colon comma:
    case True{} _v0 _v1 _v2 _v3 _v4:
      {==}
    case False{} True{} _v0 _v1 _v2 _v3:
      {==}
    case False{} False{} True{} _v0 _v1 _v2:
      {==}
    case False{} False{} False{} True{} _v0 _v1:
      {==}
    case False{} False{} False{} False{} True{} _v0:
      {==}
    case False{} False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{} False{} False{}:
      h_o

# punctuation is a bracket, a comma or a colon
law kind_plain:
  for +cp: U32
  {M3.plain(Read.kind(cp)) == True{} : Bool}

def kind_plain(cp):
  plain_at(U32.is_eq(cp, 91), U32.is_eq(cp, 93), U32.is_eq(cp, 123), U32.is_eq(cp, 125), U32.is_eq(cp, 58),
    U32.is_eq(cp, 44),
    Read.kind.other(U32.is_eq(cp, 34), U32.is_eq(cp, 92), U32.is_eq(cp, 32), U32.is_eq(cp, 10), U32.is_eq(cp, 13),
      U32.is_eq(cp, 9)),
    plain_other(U32.is_eq(cp, 34), U32.is_eq(cp, 92), U32.is_eq(cp, 32), U32.is_eq(cp, 10), U32.is_eq(cp, 13),
      U32.is_eq(cp, 9)))

# what the reader has open, the lexer's mode and buffer beside it
law kept:
  for +mode: Lex.Mode
  for +buf: List<&2, Char>
  for +toks: List<&2, Lex.Tok>
  for +gd: M1.Good
  for e: {M1.after(toks) == M1.st_of(gd) : Parse.P}
  {M1.live(mode, buf, M1.top_of(gd), M1.more_of(gd)) == M1.view(Lex.Lex{mode, buf, toks}) : Read.Read}

def kept(mode, buf, toks, gd, e):
  %Equal.sym(Parse.P, M1.after(toks), M1.st_of(gd), e) :
    {M1.live(mode, buf, M1.top_of(gd), M1.more_of(gd)) == M1.seen(mode, buf, _) : Read.Read}
  Equal.sym(Read.Read, M1.seen(mode, buf, M1.st_of(gd)), M1.live(mode, buf, M1.top_of(gd), M1.more_of(gd)),
    M1.seen_good(mode, buf, gd))

# one more token on what is open
law pushed:
  for +tok: Lex.Tok
  for +toks: List<&2, Lex.Tok>
  for +gd: M1.Good
  for e: {M1.after(toks) == M1.st_of(gd) : Parse.P}
  {Parse.step(tok, M1.st_of(gd)) == M1.after(tok <> toks) : Parse.P}

def pushed(tok, toks, gd, e):
  %e : {Parse.step(tok, _) == M1.after(tok <> toks) : Parse.P}
  Equal.sym(Parse.P, M1.after(tok <> toks), Parse.step(tok, M1.after(toks)), M1.after_push(tok, toks))

# a string that ends lands as its token does
law str_ends:
  for +txt: String
  for +toks: List<&2, Lex.Tok>
  for +gd: M1.Good
  for e: {M1.after(toks) == M1.st_of(gd) : Parse.P}
  {Read.put.str(txt, M1.top_of(gd), M1.more_of(gd)) == M1.view(Lex.Lex{Lex.Idle{}, [], Lex.TStr{txt} <> toks}) :
    Read.Read}

def str_ends(txt, toks, gd, e):
  %pushed(Lex.TStr{txt}, toks, gd, e) :
    {Read.put.str(txt, M1.top_of(gd), M1.more_of(gd)) == M1.seen(Lex.Idle{}, [], _) : Read.Read}
  M3.str_seen(gd, txt)

# a word's value, the comparisons named
def word_val(null: Bool, true: Bool, false: Bool, raw: String) -> V.Json:
  Bool.pick(V.Json, null, V.JNull{}, Bool.pick(V.Json, true, V.JBool{True{}}, Bool.pick(V.Json, false,
    V.JBool{False{}}, V.JNum{raw})))

# whether it is a word, the comparisons named
def word_ok(null: Bool, true: Bool, false: Bool, num: Bool) -> Bool:
  Bool.or(null, Bool.or(true, Bool.or(false, num)))

# the parser with a word's value, or in error when it is no word
def word_in(st: Parse.P, val: V.Json, ok: Bool) -> Parse.P:
  match st ok:
    case Parse.P{bad, root, stack} True{}:
      Parse.put(stack, root, val, bad)
    case Parse.P{_, root, stack} False{}:
      Parse.P{True{}, root, stack}

# a good state with a word's value put
law word_put:
  for +gd: M1.Good
  for +val: V.Json
  {Read.put(val, M1.top_of(gd), M1.more_of(gd)) == M1.seen(Lex.Idle{}, [], word_in(M1.st_of(gd), val, True{})) :
    Read.Read}

def word_put(gd, val):
  match gd:
    case M1.GStart{}:
      M3.put_seen(M1.GStart{}, val)
    case M1.GRoot{+root}:
      M3.put_seen(M1.GRoot{root}, val)
    case M1.GOpen{+frame, +more}:
      M3.put_seen(M1.GOpen{frame, more}, val)

# a good state after what is no word
law word_not:
  for gd: M1.Good
  for val: V.Json
  {Read.bad() == M1.seen(Lex.Idle{}, [], word_in(M1.st_of(gd), val, False{})) : Read.Read}

def word_not(gd, _val):
  match gd:
    case M1.GStart{}:
      {==}
    case M1.GRoot{_root}:
      {==}
    case M1.GOpen{_frame, _more}:
      {==}

# a word lands where the parser puts it, the comparisons named
law word_at:
  for null: Bool
  for true: Bool
  for false: Bool
  for num: Bool
  for +raw: String
  for +gd: M1.Good
  {Read.put.word(Read.word.at(null, true, false, num, raw), M1.top_of(gd), M1.more_of(gd)) == M1.seen(Lex.Idle{}, [],
    word_in(M1.st_of(gd), word_val(null, true, false, raw), word_ok(null, true, false, num))) : Read.Read}

def word_at(null, true, false, num, raw, gd):
  match null true false num:
    case True{} _v1 _v2 _v3:
      word_put(gd, V.JNull{})
    case False{} True{} _v2 _v3:
      word_put(gd, V.JBool{True{}})
    case False{} False{} True{} _v3:
      word_put(gd, V.JBool{False{}})
    case False{} False{} False{} True{}:
      word_put(gd, V.JNum{raw})
    case False{} False{} False{} False{}:
      word_not(gd, V.JNum{raw})

# the parser's own step for a word, the comparisons named
law word_step_is:
  for +raw: String
  for st: Parse.P
  for ok: Bool
  {word_in(st, Parse.word(raw), ok) == Parse.step.word.go(raw, st, ok) : Parse.P}

def word_step_is(_raw, st, ok):
  match st ok:
    case Parse.P{_bad, _root, _stack} True{}:
      {==}
    case Parse.P{_bad, _root, _stack} False{}:
      {==}

# a word lands where the parser puts it
law word_seen:
  for +raw: String
  for +gd: M1.Good
  {Read.put.word(Read.word(raw), M1.top_of(gd), M1.more_of(gd)) == M1.seen(Lex.Idle{}, [], Parse.step(Lex.TWord{raw},
    M1.st_of(gd))) : Read.Read}

def word_seen(raw, gd):
  +num = V.num.ok(raw)
  +top = M1.top_of(gd)
  +more = M1.more_of(gd)
  %word_step_is(raw, M1.st_of(gd), Parse.word.ok(raw)) :
    {Read.put.word(Read.word(raw), top, more) == M1.seen(Lex.Idle{}, [], _) : Read.Read}
  %Equal.sym(Bool, V.find.eq(raw, "null"), String.eq(raw, "null"), Facts.key_eq(raw, "null")) :
    {Read.put.word(Read.word.at(_, V.find.eq(raw, "true"), V.find.eq(raw, "false"), num, raw), top, more) ==
      M1.seen(Lex.Idle{}, [], word_in(M1.st_of(gd), Parse.word(raw), Parse.word.ok(raw))) : Read.Read}
  %Equal.sym(Bool, V.find.eq(raw, "true"), String.eq(raw, "true"), Facts.key_eq(raw, "true")) :
    {Read.put.word(Read.word.at(String.eq(raw, "null"), _, V.find.eq(raw, "false"), num, raw), top, more) ==
      M1.seen(Lex.Idle{}, [], word_in(M1.st_of(gd), Parse.word(raw), Parse.word.ok(raw))) : Read.Read}
  %Equal.sym(Bool, V.find.eq(raw, "false"), String.eq(raw, "false"), Facts.key_eq(raw, "false")) :
    {Read.put.word(Read.word.at(String.eq(raw, "null"), String.eq(raw, "true"), _, num, raw), top, more) ==
      M1.seen(Lex.Idle{}, [], word_in(M1.st_of(gd), Parse.word(raw), Parse.word.ok(raw))) : Read.Read}
  word_at(String.eq(raw, "null"), String.eq(raw, "true"), String.eq(raw, "false"), num, raw, gd)

# a character after a word: the word lands, then the character is read
law word_ends:
  for +cls: Lex.Class
  for h_c: {M3.plain(cls) == True{} : Bool}
  for +ch: Char
  for +raw: String
  for +toks: List<&2, Lex.Tok>
  for +gd: M1.Good
  for e: {M1.after(toks) == M1.st_of(gd) : Parse.P}
  {Read.after(cls, ch, Read.put.word(Read.word(raw), M1.top_of(gd), M1.more_of(gd))) == M3.next(cls, ch,
    M1.after(Lex.TWord{raw} <> toks)) : Read.Read}

def word_ends(cls, h_c, ch, raw, toks, gd, e):
  +was = Read.put.word(Read.word(raw), M1.top_of(gd), M1.more_of(gd))
  +st = Parse.step(Lex.TWord{raw}, M1.st_of(gd))
  %pushed(Lex.TWord{raw}, toks, gd, e) : {Read.after(cls, ch, was) == M3.next(cls, ch, _) : Read.Read}
  %Equal.sym(Read.Read, was, M1.seen(Lex.Idle{}, [], st), word_seen(raw, gd)) :
    {Read.after(cls, ch, _) == M3.next(cls, ch, st) : Read.Read}
  M3.after_seen(cls, h_c, ch, st)

# a character in a word
law in_word:
  for cls: Lex.Class
  for +h_c: {M3.plain(cls) == True{} : Bool}
  for +ch: Char
  for +buf: List<&2, Char>
  for +toks: List<&2, Lex.Tok>
  for +gd: M1.Good
  for +e: {M1.after(toks) == M1.st_of(gd) : Parse.P}
  {Read.in_word(cls, ch, buf, M1.top_of(gd), M1.more_of(gd)) == M1.view(Lex.step(Lex.Word{}, cls, ch, buf, toks)) :
    Read.Read}

def in_word(cls, h_c, ch, buf, toks, gd, e):
  match cls:
    case Lex.CPunct{+tok}:
      +raw = Lex.text(buf)
      +with = {Lex.TWord{raw} <> toks : List<&2, Lex.Tok>}
      %Equal.sym(Parse.P, M1.after(tok <> with), Parse.step(tok, M1.after(with)), M1.after_push(tok, with)) :
        {Read.after(Lex.CPunct{tok}, ch, Read.put.word(Read.word(raw), M1.top_of(gd), M1.more_of(gd))) ==
          M1.seen(Lex.Idle{}, [], _) : Read.Read}
      word_ends(Lex.CPunct{tok}, h_c, ch, raw, toks, gd, e)
    case Lex.CQuote{}:
      +raw = Lex.text(buf)
      word_ends(Lex.CQuote{}, h_c, ch, raw, toks, gd, e)
    case Lex.CBack{}:
      +raw = Lex.text(buf)
      Equal.trans(Read.Read, Read.after(Lex.CBack{}, ch, Read.put.word(Read.word(raw), M1.top_of(gd), M1.more_of(gd))),
        Read.bad(), M1.seen(Lex.Bad{}, [], M1.after(toks)), word_ends(Lex.CBack{}, h_c, ch, raw, toks, gd, e),
        Equal.sym(Read.Read, M1.seen(Lex.Bad{}, [], M1.after(toks)), Read.bad(), M1.seen_bad([], M1.after(toks))))
    case Lex.CSpace{}:
      +raw = Lex.text(buf)
      word_ends(Lex.CSpace{}, h_c, ch, raw, toks, gd, e)
    case Lex.COther{}:
      kept(Lex.Word{}, ch <> buf, toks, gd, e)

# a character between tokens
law in_idle:
  for cls: Lex.Class
  for +h_c: {M3.plain(cls) == True{} : Bool}
  for +ch: Char
  for +buf: List<&2, Char>
  for +toks: List<&2, Lex.Tok>
  for +gd: M1.Good
  for +e: {M1.after(toks) == M1.st_of(gd) : Parse.P}
  {Read.between(cls, ch, M1.top_of(gd), M1.more_of(gd)) == M1.view(Lex.step(Lex.Idle{}, cls, ch, buf, toks)) :
    Read.Read}

def in_idle(cls, h_c, ch, _buf, toks, gd, e):
  match cls:
    case Lex.CPunct{+tok}:
      %pushed(tok, toks, gd, e) :
        {Read.punct(tok, M1.top_of(gd), M1.more_of(gd)) == M1.seen(Lex.Idle{}, [], _) : Read.Read}
      M3.punct_seen(tok, h_c, gd)
    case Lex.CQuote{}:
      kept(Lex.Str{}, [], toks, gd, e)
    case Lex.CBack{}:
      Equal.sym(Read.Read, M1.seen(Lex.Bad{}, [], M1.after(toks)), Read.bad(), M1.seen_bad([], M1.after(toks)))
    case Lex.CSpace{}:
      kept(Lex.Idle{}, [], toks, gd, e)
    case Lex.COther{}:
      kept(Lex.Word{}, [ch], toks, gd, e)

# a control character in a string rejects the text
law str_ctrl:
  for cls: Lex.Class
  for +cp: U32
  for ecls: {Lex.classify(Chr{cp}) == cls : Lex.Class}
  for e34: {U32.is_eq(cp, 34) == False{} : Bool}
  for e92: {U32.is_eq(cp, 92) == False{} : Bool}
  for ect: {U32.is_lt(cp, 32) == True{} : Bool}
  for +buf: List<&2, Char>
  for +toks: List<&2, Lex.Tok>
  {Lex.step(Lex.Str{}, cls, Chr{cp}, buf, toks) == Lex.Lex{Lex.Bad{}, [], toks} : Lex.Lex}

def str_ctrl(cls, cp, ecls, e34, e92, ect, buf, toks):
  match cls:
    case Lex.CQuote{}:
      M2.no({Lex.step(Lex.Str{}, Lex.CQuote{}, Chr{cp}, buf, toks) == Lex.Lex{Lex.Bad{}, [], toks} : Lex.Lex},
        Equal.trans(Bool, False{}, U32.is_eq(cp, 34), True{}, Equal.sym(Bool, U32.is_eq(cp, 34), False{}, e34),
          Equal.cong(U32, Bool, xx => U32.is_eq(xx, 34), cp, 34, M5.cls_quote(Chr{cp}, ecls))))
    case Lex.CBack{}:
      M2.no({Lex.step(Lex.Str{}, Lex.CBack{}, Chr{cp}, buf, toks) == Lex.Lex{Lex.Bad{}, [], toks} : Lex.Lex},
        Equal.trans(Bool, False{}, U32.is_eq(cp, 92), True{}, Equal.sym(Bool, U32.is_eq(cp, 92), False{}, e92),
          Equal.cong(U32, Bool, xx => U32.is_eq(xx, 92), cp, 92, M5.cls_back(Chr{cp}, ecls))))
    case Lex.CPunct{_tok}:
      %Equal.sym(Bool, U32.is_lt(cp, 32), True{}, ect) :
        {Lex.step.str.go(Chr{cp}, buf, toks, _) == Lex.Lex{Lex.Bad{}, [], toks} : Lex.Lex}
      {==}
    case Lex.CSpace{}:
      %Equal.sym(Bool, U32.is_lt(cp, 32), True{}, ect) :
        {Lex.step.str.go(Chr{cp}, buf, toks, _) == Lex.Lex{Lex.Bad{}, [], toks} : Lex.Lex}
      {==}
    case Lex.COther{}:
      %Equal.sym(Bool, U32.is_lt(cp, 32), True{}, ect) :
        {Lex.step.str.go(Chr{cp}, buf, toks, _) == Lex.Lex{Lex.Bad{}, [], toks} : Lex.Lex}
      {==}

# a character in a string, the comparisons named
law in_str:
  for quote: Bool
  for back: Bool
  for ctrl: Bool
  for +cp: U32
  for e34: {U32.is_eq(cp, 34) == quote : Bool}
  for e92: {U32.is_eq(cp, 92) == back : Bool}
  for ect: {U32.is_lt(cp, 32) == ctrl : Bool}
  for +buf: List<&2, Char>
  for +toks: List<&2, Lex.Tok>
  for +gd: M1.Good
  for +e: {M1.after(toks) == M1.st_of(gd) : Parse.P}
  {Read.in_str(quote, back, ctrl, Chr{cp}, buf, M1.top_of(gd), M1.more_of(gd)) ==
    M1.view(Lex.feed(Chr{cp}, Lex.Lex{Lex.Str{}, buf, toks})) : Read.Read}

def in_str(quote, back, ctrl, cp, e34, e92, ect, buf, toks, gd, e):
  match quote back ctrl:
    case True{} _v1 _v2:
      +top = M1.top_of(gd)
      +more = M1.more_of(gd)
      %Equal.sym(U32, cp, 34, Words.ueq(cp, 34, e34)) :
        {Read.put.str(Lex.text(buf), top, more) == M1.view(Lex.feed(Chr{_}, Lex.Lex{Lex.Str{}, buf, toks})) : Read.Read}
      str_ends(Lex.text(buf), toks, gd, e)
    case False{} True{} _v2:
      +top = M1.top_of(gd)
      +more = M1.more_of(gd)
      %Equal.sym(U32, cp, 92, Words.ueq(cp, 92, e92)) :
        {Read.Read{Lex.Esc{}, buf, top, more} == M1.view(Lex.feed(Chr{_}, Lex.Lex{Lex.Str{}, buf, toks})) : Read.Read}
      kept(Lex.Esc{}, buf, toks, gd, e)
    case False{} False{} True{}:
      %Equal.sym(Lex.Lex, Lex.feed(Chr{cp}, Lex.Lex{Lex.Str{}, buf, toks}), Lex.Lex{Lex.Bad{}, [], toks},
        str_ctrl(Lex.classify(Chr{cp}), cp, {==}, e34, e92, ect, buf, toks)) : {Read.bad() == M1.view(_) : Read.Read}
      Equal.sym(Read.Read, M1.seen(Lex.Bad{}, [], M1.after(toks)), Read.bad(), M1.seen_bad([], M1.after(toks)))
    case False{} False{} False{}:
      +top = M1.top_of(gd)
      +more = M1.more_of(gd)
      %Equal.sym(Lex.Lex, Lex.feed(Chr{cp}, Lex.Lex{Lex.Str{}, buf, toks}), Lex.Lex{Lex.Str{}, Chr{cp} <> buf, toks},
        M6.str_other(Lex.classify(Chr{cp}), cp, {==}, e34, e92, ect, buf, toks)) :
          {Read.Read{Lex.Str{}, Chr{cp} <> buf, top, more} == M1.view(_) : Read.Read}
      kept(Lex.Str{}, Chr{cp} <> buf, toks, gd, e)

# a step no escape makes
law no_step:
  for +got: Lex.Lex
  for +toks: List<&2, Lex.Tok>
  for +gd: M1.Good
  for h: {False{} == True{} : Bool}
  {Read.in_esc(got, M1.top_of(gd), M1.more_of(gd)) == M1.view(M4.under(got, toks)) : Read.Read}

def no_step(got, toks, gd, h):
  M2.no({Read.in_esc(got, M1.top_of(gd), M1.more_of(gd)) == M1.view(M4.under(got, toks)) : Read.Read}, h)

# a character in an escape
law in_esc:
  for got: Lex.Lex
  for h_p: {M4.plain(got) == True{} : Bool}
  for +toks: List<&2, Lex.Tok>
  for +gd: M1.Good
  for +e: {M1.after(toks) == M1.st_of(gd) : Parse.P}
  {Read.in_esc(got, M1.top_of(gd), M1.more_of(gd)) == M1.view(M4.under(got, toks)) : Read.Read}

def in_esc(got, h_p, toks, gd, e):
  match got:
    case Lex.Lex{Lex.Idle{}, +buf, Nil{}}:
      kept(Lex.Idle{}, buf, toks, gd, e)
    case Lex.Lex{Lex.Idle{}, Con{+ch, +buf}, Con{+tok, +rest}}:
      no_step(Lex.Lex{Lex.Idle{}, ch <> buf, tok <> rest}, toks, gd, h_p)
    case Lex.Lex{Lex.Idle{}, Nil{}, Con{Lex.TStr{+txt}, Nil{}}}:
      str_ends(txt, toks, gd, e)
    case Lex.Lex{Lex.Idle{}, Nil{}, Con{Lex.TStr{+txt}, Con{+tok, +rest}}}:
      no_step(Lex.Lex{Lex.Idle{}, [], Lex.TStr{txt} <> tok <> rest}, toks, gd, h_p)
    case Lex.Lex{Lex.Idle{}, Nil{}, Con{Lex.TOpenArr{}, +rest}}:
      no_step(Lex.Lex{Lex.Idle{}, [], Lex.TOpenArr{} <> rest}, toks, gd, h_p)
    case Lex.Lex{Lex.Idle{}, Nil{}, Con{Lex.TCloseArr{}, +rest}}:
      no_step(Lex.Lex{Lex.Idle{}, [], Lex.TCloseArr{} <> rest}, toks, gd, h_p)
    case Lex.Lex{Lex.Idle{}, Nil{}, Con{Lex.TOpenObj{}, +rest}}:
      no_step(Lex.Lex{Lex.Idle{}, [], Lex.TOpenObj{} <> rest}, toks, gd, h_p)
    case Lex.Lex{Lex.Idle{}, Nil{}, Con{Lex.TCloseObj{}, +rest}}:
      no_step(Lex.Lex{Lex.Idle{}, [], Lex.TCloseObj{} <> rest}, toks, gd, h_p)
    case Lex.Lex{Lex.Idle{}, Nil{}, Con{Lex.TColon{}, +rest}}:
      no_step(Lex.Lex{Lex.Idle{}, [], Lex.TColon{} <> rest}, toks, gd, h_p)
    case Lex.Lex{Lex.Idle{}, Nil{}, Con{Lex.TComma{}, +rest}}:
      no_step(Lex.Lex{Lex.Idle{}, [], Lex.TComma{} <> rest}, toks, gd, h_p)
    case Lex.Lex{Lex.Idle{}, Nil{}, Con{Lex.TWord{+raw}, +rest}}:
      no_step(Lex.Lex{Lex.Idle{}, [], Lex.TWord{raw} <> rest}, toks, gd, h_p)
    case Lex.Lex{Lex.Idle{}, Nil{}, Con{Lex.TBad{}, +rest}}:
      no_step(Lex.Lex{Lex.Idle{}, [], Lex.TBad{} <> rest}, toks, gd, h_p)
    case Lex.Lex{Lex.Word{}, +buf, Nil{}}:
      kept(Lex.Word{}, buf, toks, gd, e)
    case Lex.Lex{Lex.Word{}, +buf, Con{+tok, +rest}}:
      no_step(Lex.Lex{Lex.Word{}, buf, tok <> rest}, toks, gd, h_p)
    case Lex.Lex{Lex.Str{}, +buf, Nil{}}:
      kept(Lex.Str{}, buf, toks, gd, e)
    case Lex.Lex{Lex.Str{}, +buf, Con{+tok, +rest}}:
      no_step(Lex.Lex{Lex.Str{}, buf, tok <> rest}, toks, gd, h_p)
    case Lex.Lex{Lex.Esc{}, +buf, Nil{}}:
      kept(Lex.Esc{}, buf, toks, gd, e)
    case Lex.Lex{Lex.Esc{}, +buf, Con{+tok, +rest}}:
      no_step(Lex.Lex{Lex.Esc{}, buf, tok <> rest}, toks, gd, h_p)
    case Lex.Lex{Lex.Uni{+left, +acc}, +buf, Nil{}}:
      kept(Lex.Uni{left, acc}, buf, toks, gd, e)
    case Lex.Lex{Lex.Uni{+left, +acc}, +buf, Con{+tok, +rest}}:
      no_step(Lex.Lex{Lex.Uni{left, acc}, buf, tok <> rest}, toks, gd, h_p)
    case Lex.Lex{Lex.Hi{+hi}, +buf, Nil{}}:
      kept(Lex.Hi{hi}, buf, toks, gd, e)
    case Lex.Lex{Lex.Hi{+hi}, +buf, Con{+tok, +rest}}:
      no_step(Lex.Lex{Lex.Hi{hi}, buf, tok <> rest}, toks, gd, h_p)
    case Lex.Lex{Lex.HiEsc{+hi}, +buf, Nil{}}:
      kept(Lex.HiEsc{hi}, buf, toks, gd, e)
    case Lex.Lex{Lex.HiEsc{+hi}, +buf, Con{+tok, +rest}}:
      no_step(Lex.Lex{Lex.HiEsc{hi}, buf, tok <> rest}, toks, gd, h_p)
    case Lex.Lex{Lex.Lo{+left, +acc, +hi}, +buf, Nil{}}:
      kept(Lex.Lo{left, acc, hi}, buf, toks, gd, e)
    case Lex.Lex{Lex.Lo{+left, +acc, +hi}, +buf, Con{+tok, +rest}}:
      no_step(Lex.Lex{Lex.Lo{left, acc, hi}, buf, tok <> rest}, toks, gd, h_p)
    case Lex.Lex{Lex.Bad{}, +buf, Nil{}}:
      Equal.sym(Read.Read, M1.seen(Lex.Bad{}, buf, M1.after(toks)), Read.bad(), M1.seen_bad(buf, M1.after(toks)))
    case Lex.Lex{Lex.Bad{}, +buf, Con{+tok, +rest}}:
      no_step(Lex.Lex{Lex.Bad{}, buf, tok <> rest}, toks, gd, h_p)

# a character in an escape, what the lexer gives over the tokens it has beside
# what it gives over none
law esc_adds:
  for +got: Lex.Lex
  for +own: Lex.Lex
  for +toks: List<&2, Lex.Tok>
  for both: M4.adds(got, own, toks)
  for +gd: M1.Good
  for +e: {M1.after(toks) == M1.st_of(gd) : Parse.P}
  {Read.in_esc(own, M1.top_of(gd), M1.more_of(gd)) == M1.view(got) : Read.Read}

def esc_adds(got, own, toks, both, gd, e):
  (same, h_p) = both
  %Equal.sym(Lex.Lex, got, M4.under(own, toks), same) :
    {Read.in_esc(own, M1.top_of(gd), M1.more_of(gd)) == M1.view(_) : Read.Read}
  in_esc(own, h_p, toks, gd, e)

# a character, in a good state
law feed_good:
  for mode: Lex.Mode
  for +cp: U32
  for +buf: List<&2, Char>
  for +toks: List<&2, Lex.Tok>
  for +gd: M1.Good
  for +e: {M1.after(toks) == M1.st_of(gd) : Parse.P}
  {Read.feed(Chr{cp}, M1.live(mode, buf, M1.top_of(gd), M1.more_of(gd))) ==
    M1.view(Lex.feed(Chr{cp}, Lex.Lex{mode, buf, toks})) : Read.Read}

def feed_good(mode, cp, buf, toks, gd, e):
  match mode:
    case Lex.Idle{}:
      +ch = {Chr{cp} : Char}
      %kind_same(cp) : {Read.between(Read.kind(cp), ch, M1.top_of(gd), M1.more_of(gd)) ==
        M1.view(Lex.step(Lex.Idle{}, _,
        ch, buf, toks)) : Read.Read}
      in_idle(Read.kind(cp), kind_plain(cp), ch, buf, toks, gd, e)
    case Lex.Word{}:
      +ch = {Chr{cp} : Char}
      %kind_same(cp) : {Read.in_word(Read.kind(cp), ch, buf, M1.top_of(gd), M1.more_of(gd)) ==
        M1.view(Lex.step(Lex.Word{}, _, ch, buf, toks)) : Read.Read}
      in_word(Read.kind(cp), kind_plain(cp), ch, buf, toks, gd, e)
    case Lex.Str{}:
      in_str(U32.is_eq(cp, 34), U32.is_eq(cp, 92), U32.is_lt(cp, 32), cp, {==}, {==}, {==}, buf, toks, gd, e)
    case Lex.Esc{}:
      +ch = {Chr{cp} : Char}
      esc_adds(Lex.feed(ch, Lex.Lex{Lex.Esc{}, buf, toks}), Lex.feed(ch, Lex.Lex{Lex.Esc{}, buf, []}), toks,
        M4.adds_escaping(Lex.Esc{}, {==}, ch, buf, toks), gd, e)
    case Lex.Uni{+left, +acc}:
      +ch = {Chr{cp} : Char}
      esc_adds(Lex.feed(ch, Lex.Lex{Lex.Uni{left, acc}, buf, toks}),
        Lex.feed(ch, Lex.Lex{Lex.Uni{left, acc}, buf, []}), toks,
        M4.adds_escaping(Lex.Uni{left, acc}, {==}, ch, buf, toks), gd, e)
    case Lex.Hi{+hi}:
      +ch = {Chr{cp} : Char}
      esc_adds(Lex.feed(ch, Lex.Lex{Lex.Hi{hi}, buf, toks}), Lex.feed(ch, Lex.Lex{Lex.Hi{hi}, buf, []}), toks,
        M4.adds_escaping(Lex.Hi{hi}, {==}, ch, buf, toks), gd, e)
    case Lex.HiEsc{+hi}:
      +ch = {Chr{cp} : Char}
      esc_adds(Lex.feed(ch, Lex.Lex{Lex.HiEsc{hi}, buf, toks}), Lex.feed(ch, Lex.Lex{Lex.HiEsc{hi}, buf, []}), toks,
        M4.adds_escaping(Lex.HiEsc{hi}, {==}, ch, buf, toks), gd, e)
    case Lex.Lo{+left, +acc, +hi}:
      +ch = {Chr{cp} : Char}
      esc_adds(Lex.feed(ch, Lex.Lex{Lex.Lo{left, acc, hi}, buf, toks}),
        Lex.feed(ch, Lex.Lex{Lex.Lo{left, acc, hi}, buf, []}), toks,
        M4.adds_escaping(Lex.Lo{left, acc, hi}, {==}, ch, buf, toks), gd, e)
    case Lex.Bad{}:
      Equal.sym(Read.Read, M1.seen(Lex.Bad{}, [], M1.after(toks)), Read.bad(), M1.seen_bad([], M1.after(toks)))

# more tokens on a dead state
law dead_view:
  for own: Lex.Lex
  for +toks: List<&2, Lex.Tok>
  for h_d: {M1.dead(M1.after(toks)) == True{} : Bool}
  {Read.bad() == M1.view(M4.under(own, toks)) : Read.Read}

def dead_view(own, toks, h_d):
  match own:
    case Lex.Lex{+mode, +buf, +new}:
      +all = List.append(&2, Lex.Tok, new, toks)
      Equal.sym(Read.Read, M1.seen(mode, buf, M1.after(all)), Read.bad(), M1.seen_dead(mode, buf, M1.after(all),
        M1.dead_more(new, toks, h_d)))

# a character, in a dead state
law feed_dead:
  for +mode: Lex.Mode
  for +cp: U32
  for +buf: List<&2, Char>
  for +toks: List<&2, Lex.Tok>
  for h_d: {M1.dead(M1.after(toks)) == True{} : Bool}
  {Read.bad() == M1.view(Lex.feed(Chr{cp}, Lex.Lex{mode, buf, toks})) : Read.Read}

def feed_dead(mode, cp, buf, toks, h_d):
  +own = Lex.feed(Chr{cp}, Lex.Lex{mode, buf, []})
  %Equal.sym(Lex.Lex, Lex.feed(Chr{cp}, Lex.Lex{mode, buf, toks}), M4.under(own, toks), M4.under_feed(mode, Chr{cp},
    buf, toks)) : {Read.bad() == M1.view(_) : Read.Read}
  dead_view(own, toks, h_d)

# a dead state, by what it is
law dead_by:
  for +toks: List<&2, Lex.Tok>
  for +st: Parse.P
  for e: {M1.after(toks) == st : Parse.P}
  for h_d: {M1.dead(st) == True{} : Bool}
  {M1.dead(M1.after(toks)) == True{} : Bool}

def dead_by(toks, st, e, h_d):
  Equal.trans(Bool, M1.dead(M1.after(toks)), M1.dead(st), True{}, Equal.cong(Parse.P, Bool, zz => M1.dead(zz),
    M1.after(toks), st, e), h_d)

# a character, the parser's state named
law feed_at:
  for st: Parse.P
  for +mode: Lex.Mode
  for +cp: U32
  for +buf: List<&2, Char>
  for +toks: List<&2, Lex.Tok>
  for +e: {M1.after(toks) == st : Parse.P}
  {Read.feed(Chr{cp}, M1.seen(mode, buf, st)) == M1.view(Lex.feed(Chr{cp}, Lex.Lex{mode, buf, toks})) : Read.Read}

def feed_at(st, mode, cp, buf, toks, e):
  match st:
    case Parse.P{True{}, +root, +stack}:
      feed_dead(mode, cp, buf, toks, dead_by(toks, Parse.P{True{}, root, stack}, e, {==}))
    case Parse.P{False{}, None{}, Nil{}}:
      feed_good(mode, cp, buf, toks, M1.GStart{}, e)
    case Parse.P{False{}, None{}, Con{+frame, +more}}:
      feed_good(mode, cp, buf, toks, M1.GOpen{frame, more}, e)
    case Parse.P{False{}, Some{+val}, Nil{}}:
      feed_good(mode, cp, buf, toks, M1.GRoot{val}, e)
    case Parse.P{False{}, Some{+val}, Con{+frame, +more}}:
      feed_dead(mode, cp, buf, toks, dead_by(toks, Parse.P{False{}, Some{val}, frame <> more}, e, {==}))

# what the reader ends with is what the parser ends with
law root_seen:
  for buf: List<&2, Char>
  for st: Parse.P
  {Read.finish(M1.seen(Lex.Idle{}, buf, st)) == Parse.finish(st) : Maybe<&2, V.Json>}

def root_seen(_buf, st):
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

# the end of the text between tokens
law ends_idle:
  for buf: List<&2, Char>
  for st: Parse.P
  {Read.finish.word(M1.seen(Lex.Idle{}, buf, st)) == Parse.finish(st) : Maybe<&2, V.Json>}

def ends_idle(_buf, st):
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

# the end of the text in a word, in a good state
law ends_word.good:
  for +buf: List<&2, Char>
  for +gd: M1.Good
  {Read.finish(Read.put.word(Read.word(Lex.text(buf)), M1.top_of(gd), M1.more_of(gd))) ==
    Parse.finish(Parse.step(Lex.TWord{Lex.text(buf)}, M1.st_of(gd))) : Maybe<&2, V.Json>}

def ends_word.good(buf, gd):
  +raw = Lex.text(buf)
  +st = Parse.step(Lex.TWord{raw}, M1.st_of(gd))
  %Equal.sym(Read.Read, Read.put.word(Read.word(raw), M1.top_of(gd), M1.more_of(gd)), M1.seen(Lex.Idle{}, [], st),
    word_seen(raw, gd)) : {Read.finish(_) == Parse.finish(st) : Maybe<&2, V.Json>}
  root_seen([], st)

# the end of the text in a word
law ends_word:
  for +buf: List<&2, Char>
  for st: Parse.P
  {Read.finish.word(M1.seen(Lex.Word{}, buf, st)) == Parse.finish(Parse.step(Lex.TWord{Lex.text(buf)}, st)) :
    Maybe<&2, V.Json>}

def ends_word(buf, st):
  match st:
    case Parse.P{True{}, +root, +stack}:
      +tok = {Lex.TWord{Lex.text(buf)} : Lex.Tok}
      +was = {Parse.P{True{}, root, stack} : Parse.P}
      Equal.sym(Maybe<&2, V.Json>, Parse.finish(Parse.step(tok, was)), None{}, M1.dead_finish(Parse.step(tok, was),
        M1.dead_step(tok, was, {==})))
    case Parse.P{False{}, None{}, Nil{}}:
      ends_word.good(buf, M1.GStart{})
    case Parse.P{False{}, None{}, Con{+frame, +more}}:
      ends_word.good(buf, M1.GOpen{frame, more})
    case Parse.P{False{}, Some{+val}, Nil{}}:
      ends_word.good(buf, M1.GRoot{val})
    case Parse.P{False{}, Some{+val}, Con{+frame, +more}}:
      +tok = {Lex.TWord{Lex.text(buf)} : Lex.Tok}
      +was = {Parse.P{False{}, Some{val}, frame <> more} : Parse.P}
      Equal.sym(Maybe<&2, V.Json>, Parse.finish(Parse.step(tok, was)), None{}, M1.dead_finish(Parse.step(tok, was),
        M1.dead_step(tok, was, {==})))


# an error gives no value
law error_ends:
  for st: Parse.P
  {None{} == Parse.finish(Parse.step(Lex.TBad{}, st)) : Maybe<&2, V.Json>}

def error_ends(st):
  match st:
    case Parse.P{_bad, _root, _stack}:
      {==}

# the parser after the last token the lexer's mode leaves
def ended(mode: Lex.Mode, buf: List<&2, Char>, st: Parse.P) -> Maybe<&2, V.Json>:
  match mode:
    case Lex.Idle{}:
      Parse.finish(st)
    case Lex.Word{}:
      Parse.finish(Parse.step(Lex.TWord{Lex.text(buf)}, st))
    case _:
      None{}

# the end of the text
law ends:
  for mode: Lex.Mode
  for +buf: List<&2, Char>
  for st: Parse.P
  {Read.finish.word(M1.seen(mode, buf, st)) == ended(mode, buf, st) : Maybe<&2, V.Json>}

def ends(mode, buf, st):
  match mode:
    case Lex.Idle{}:
      ends_idle(buf, st)
    case Lex.Word{}:
      ends_word(buf, st)
    case Lex.Str{}:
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
    case Lex.Esc{}:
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
    case Lex.Uni{_left, _acc}:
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
    case Lex.Hi{_hi}:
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
    case Lex.HiEsc{_hi}:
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
    case Lex.Lo{_left, _acc, _hi}:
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
    case Lex.Bad{}:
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

# that is what the parser gives on the lexer's tokens
law ended_is:
  for mode: Lex.Mode
  for +buf: List<&2, Char>
  for +toks: List<&2, Lex.Tok>
  {ended(mode, buf, M1.after(toks)) == Parse.finish(Parse.run(Lex.finish(Lex.Lex{mode, buf, toks}), M1.from())) :
    Maybe<&2, V.Json>}

def ended_is(mode, buf, toks):
  match mode:
    case Lex.Idle{}:
      {==}
    case Lex.Word{}:
      +tok = {Lex.TWord{Lex.text(buf)} : Lex.Tok}
      Equal.cong(Parse.P, Maybe<&2, V.Json>, zz => Parse.finish(zz), Parse.step(tok, M1.after(toks)),
        M1.after(tok <> toks), Equal.sym(Parse.P, M1.after(tok <> toks), Parse.step(tok, M1.after(toks)),
          M1.after_push(tok, toks)))
    case Lex.Str{}:
      +err = Equal.trans(Maybe<&2, V.Json>, None{}, Parse.finish(Parse.step(Lex.TBad{}, M1.after(toks))),
        Parse.finish(M1.after(Lex.TBad{} <> toks)), error_ends(M1.after(toks)), Equal.cong(Parse.P, Maybe<&2, V.Json>,
          zz => Parse.finish(zz), Parse.step(Lex.TBad{}, M1.after(toks)), M1.after(Lex.TBad{} <> toks),
            Equal.sym(Parse.P,
            M1.after(Lex.TBad{} <> toks), Parse.step(Lex.TBad{}, M1.after(toks)), M1.after_push(Lex.TBad{}, toks))))
      err
    case Lex.Esc{}:
      +err = Equal.trans(Maybe<&2, V.Json>, None{}, Parse.finish(Parse.step(Lex.TBad{}, M1.after(toks))),
        Parse.finish(M1.after(Lex.TBad{} <> toks)), error_ends(M1.after(toks)), Equal.cong(Parse.P, Maybe<&2, V.Json>,
          zz => Parse.finish(zz), Parse.step(Lex.TBad{}, M1.after(toks)), M1.after(Lex.TBad{} <> toks),
            Equal.sym(Parse.P,
            M1.after(Lex.TBad{} <> toks), Parse.step(Lex.TBad{}, M1.after(toks)), M1.after_push(Lex.TBad{}, toks))))
      err
    case Lex.Uni{_left, _acc}:
      +err = Equal.trans(Maybe<&2, V.Json>, None{}, Parse.finish(Parse.step(Lex.TBad{}, M1.after(toks))),
        Parse.finish(M1.after(Lex.TBad{} <> toks)), error_ends(M1.after(toks)), Equal.cong(Parse.P, Maybe<&2, V.Json>,
          zz => Parse.finish(zz), Parse.step(Lex.TBad{}, M1.after(toks)), M1.after(Lex.TBad{} <> toks),
            Equal.sym(Parse.P,
            M1.after(Lex.TBad{} <> toks), Parse.step(Lex.TBad{}, M1.after(toks)), M1.after_push(Lex.TBad{}, toks))))
      err
    case Lex.Hi{_hi}:
      +err = Equal.trans(Maybe<&2, V.Json>, None{}, Parse.finish(Parse.step(Lex.TBad{}, M1.after(toks))),
        Parse.finish(M1.after(Lex.TBad{} <> toks)), error_ends(M1.after(toks)), Equal.cong(Parse.P, Maybe<&2, V.Json>,
          zz => Parse.finish(zz), Parse.step(Lex.TBad{}, M1.after(toks)), M1.after(Lex.TBad{} <> toks),
            Equal.sym(Parse.P,
            M1.after(Lex.TBad{} <> toks), Parse.step(Lex.TBad{}, M1.after(toks)), M1.after_push(Lex.TBad{}, toks))))
      err
    case Lex.HiEsc{_hi}:
      +err = Equal.trans(Maybe<&2, V.Json>, None{}, Parse.finish(Parse.step(Lex.TBad{}, M1.after(toks))),
        Parse.finish(M1.after(Lex.TBad{} <> toks)), error_ends(M1.after(toks)), Equal.cong(Parse.P, Maybe<&2, V.Json>,
          zz => Parse.finish(zz), Parse.step(Lex.TBad{}, M1.after(toks)), M1.after(Lex.TBad{} <> toks),
            Equal.sym(Parse.P,
            M1.after(Lex.TBad{} <> toks), Parse.step(Lex.TBad{}, M1.after(toks)), M1.after_push(Lex.TBad{}, toks))))
      err
    case Lex.Lo{_left, _acc, _hi}:
      +err = Equal.trans(Maybe<&2, V.Json>, None{}, Parse.finish(Parse.step(Lex.TBad{}, M1.after(toks))),
        Parse.finish(M1.after(Lex.TBad{} <> toks)), error_ends(M1.after(toks)), Equal.cong(Parse.P, Maybe<&2, V.Json>,
          zz => Parse.finish(zz), Parse.step(Lex.TBad{}, M1.after(toks)), M1.after(Lex.TBad{} <> toks),
            Equal.sym(Parse.P,
            M1.after(Lex.TBad{} <> toks), Parse.step(Lex.TBad{}, M1.after(toks)), M1.after_push(Lex.TBad{}, toks))))
      err
    case Lex.Bad{}:
      +err = Equal.trans(Maybe<&2, V.Json>, None{}, Parse.finish(Parse.step(Lex.TBad{}, M1.after(toks))),
        Parse.finish(M1.after(Lex.TBad{} <> toks)), error_ends(M1.after(toks)), Equal.cong(Parse.P, Maybe<&2, V.Json>,
          zz => Parse.finish(zz), Parse.step(Lex.TBad{}, M1.after(toks)), M1.after(Lex.TBad{} <> toks),
            Equal.sym(Parse.P,
            M1.after(Lex.TBad{} <> toks), Parse.step(Lex.TBad{}, M1.after(toks)), M1.after_push(Lex.TBad{}, toks))))
      err

# every character, then the end
law run_seen:
  for +txt: String
  for +lx: Lex.Lex
  {Read.run(txt, M1.view(lx)) == Parse.finish(Parse.run(Lex.finish(Lex.run(String.to_list(txt), lx)), M1.from())) :
    Maybe<&2, V.Json>}

def run_seen(txt, lx):
  match txt lx:
    case SNil{} Lex.Lex{+mode, +buf, +toks}:
      Equal.trans(Maybe<&2, V.Json>, Read.finish.word(M1.seen(mode, buf, M1.after(toks))), ended(mode, buf,
        M1.after(toks)), Parse.finish(Parse.run(Lex.finish(Lex.Lex{mode, buf, toks}), M1.from())), ends(mode, buf,
        M1.after(toks)), ended_is(mode, buf, toks))
    case SCon{Chr{+cp}, +tl} Lex.Lex{+mode, +buf, +toks}:
      +was = {Lex.Lex{mode, buf, toks} : Lex.Lex}
      %Equal.sym(Read.Read, Read.feed(Chr{cp}, M1.view(was)), M1.view(Lex.feed(Chr{cp}, was)), feed_at(M1.after(toks),
        mode, cp, buf, toks, {==})) : {Read.run(tl, _) == Parse.finish(Parse.run(Lex.finish(Lex.run(String.to_list(tl),
          Lex.feed(Chr{cp}, was))), M1.from())) : Maybe<&2, V.Json>}
      run_seen(tl, Lex.feed(Chr{cp}, was))

# the reader gives what the parser gives on the lexer's tokens
law told:
  for +txt: String
  {Parse.parse(txt) == Read.parse(txt) : Maybe<&2, V.Json>}

def told(txt):
  Equal.sym(Maybe<&2, V.Json>, Read.parse(txt), Parse.parse(txt), run_seen(txt, Lex.Lex{Lex.Idle{}, [], []}))
