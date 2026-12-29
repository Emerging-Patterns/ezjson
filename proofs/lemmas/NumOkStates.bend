# num.ok's states against the number grammar
import Base
import ../../src/value.bend as V

# RFC 8259 §6: num.ok's states against the grammar. One lemma per state,
# from the last state back to the start; each `_at` lemma takes the answer
# of one character test as a parameter, so it can match on it

# num.ok.go over a list of characters
def nok_cs(cs: List<&2, Char>, st: V.Num) -> Bool:
  match cs:
    case Nil{}:
      V.num.ok.done(st)
    case ch <> tl:
      nok_cs(tl, V.num.ok.step(st, Char.to_u32(ch)))

# num.ok.go over a text is over its characters
law nok_str:
  for txt: String
  for st: V.Num
  {V.num.ok.go(txt, st) == nok_cs(String.to_list(txt), st) : Bool}

def nok_str(txt, st):
  match txt:
    case SNil{}:
      {==}
    case SCon{+ch, tl}:
      nok_str(tl, V.num.ok.step(st, Char.to_u32(ch)))

# a rejected number stays rejected
law st_bad:
  for +cs: List<&2, Char>
  {nok_cs(cs, V.NBad{}) == False{} : Bool}

def st_bad(cs):
  match cs:
    case Nil{}:
      {==}
    case _ch <> tl:
      st_bad(tl)
