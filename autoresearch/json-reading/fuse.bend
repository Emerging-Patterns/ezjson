import Base
import ../ezjson/src/value.bend as V
import ../ezjson/src/lex.bend as Lex
import ../ezjson/src/parse.bend as Parse

type F is Data:
  F{mode: Lex.Mode, buf: List<&2, Char>, st: Parse.P}

# the tokens a char ended, the last first, into the parser
def told(toks: List<&2, Lex.Tok>, st: Parse.P) -> Parse.P:
  match toks:
    case Nil{}: st
    case Con{t, Nil{}}: Parse.step(t, st)
    case Con{t, Con{u, _}}: Parse.step(t, Parse.step(u, st))

def on(lx: Lex.Lex, st: Parse.P) -> F:
  Lex.Lex{mode, buf, toks} = lx
  F{mode, buf, told(toks, st)}

def feed(+c: Char, f: F) -> F:
  F{mode, buf, st} = f
  on(Lex.feed(c, Lex.Lex{mode, buf, []}), st)

def end(lx: Lex.Lex, st: Parse.P) -> Maybe<&2, V.Json>:
  Parse.finish(Parse.run(Lex.finish(lx), st))

def go(txt: String, f: F) -> Maybe<&2, V.Json>:
  match txt:
    case SNil{}:
      F{mode, buf, st} = f
      end(Lex.Lex{mode, buf, []}, st)
    case SCon{c, t}: go(t, feed(c, f))

def parse(txt: String) -> Maybe<&2, V.Json>:
  go(txt, F{Lex.Idle{}, [], Parse.P{False{}, None{}, Nil{}}})
