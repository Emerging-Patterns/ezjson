# `print.down` writes what `print.onto` does, by its loop or without
import Base
import ../../src/value.bend as V
import ../../src/print.bend as Print

# the loop writes what the work says
law loop_same:
  for +fuel: Nat
  for +work: List<&2, Print.Work>
  for +out: String
  {Print.print.loop(fuel, work, out) == Print.print.work(work, out) : String}

# by the fuel, a step at a time: each leaves work that says the same
def loop_same(fuel, work, out):
  match fuel work:
    case 0n Nil{}:
      {==}
    case 1n+_ Nil{}:
      {==}
    case 0n Con{_, _}:
      {==}
    case 1n+less Con{Print.Mark{char}, rest}:
      loop_same(less, rest, SCon{char, out})
    case 1n+less Con{Print.Put{V.JArr{items}}, rest}:
      loop_same(less, Print.Put{items} <> Print.Mark{']'} <> rest, SCon{'[', out})
    case 1n+less Con{Print.Put{V.JObj{pairs}}, rest}:
      loop_same(less, Print.Put{pairs} <> Print.Mark{'}'} <> rest, SCon{'{', out})
    case 1n+less Con{Print.Put{V.JCons{h, V.JNil{}}}, rest}:
      loop_same(less, Print.Put{h} <> rest, out)
    case 1n+less Con{Print.Put{V.JCons{h, V.JNull{}}}, rest}:
      loop_same(less, Print.Put{h} <> Print.Mark{','} <> Print.Put{V.JNull{}} <> rest, out)
    case 1n+less Con{Print.Put{V.JCons{h, V.JBool{x0}}}, rest}:
      loop_same(less, Print.Put{h} <> Print.Mark{','} <> Print.Put{V.JBool{x0}} <> rest, out)
    case 1n+less Con{Print.Put{V.JCons{h, V.JNum{x0}}}, rest}:
      loop_same(less, Print.Put{h} <> Print.Mark{','} <> Print.Put{V.JNum{x0}} <> rest, out)
    case 1n+less Con{Print.Put{V.JCons{h, V.JStr{x0}}}, rest}:
      loop_same(less, Print.Put{h} <> Print.Mark{','} <> Print.Put{V.JStr{x0}} <> rest, out)
    case 1n+less Con{Print.Put{V.JCons{h, V.JArr{x0}}}, rest}:
      loop_same(less, Print.Put{h} <> Print.Mark{','} <> Print.Put{V.JArr{x0}} <> rest, out)
    case 1n+less Con{Print.Put{V.JCons{h, V.JObj{x0}}}, rest}:
      loop_same(less, Print.Put{h} <> Print.Mark{','} <> Print.Put{V.JObj{x0}} <> rest, out)
    case 1n+less Con{Print.Put{V.JCons{h, V.JCons{x0, x1}}}, rest}:
      loop_same(less, Print.Put{h} <> Print.Mark{','} <> Print.Put{V.JCons{x0, x1}} <> rest, out)
    case 1n+less Con{Print.Put{V.JCons{h, V.JPair{x0, x1, x2}}}, rest}:
      loop_same(less, Print.Put{h} <> Print.Mark{','} <> Print.Put{V.JPair{x0, x1, x2}} <> rest, out)
    case 1n+less Con{Print.Put{V.JCons{h, V.JSpan{x0, x1}}}, rest}:
      loop_same(less, Print.Put{h} <> Print.Mark{','} <> Print.Put{V.JSpan{x0, x1}} <> rest, out)
    case 1n+less Con{Print.Put{V.JCons{h, V.JBind{x0, x1, x2, x3}}}, rest}:
      loop_same(less, Print.Put{h} <> Print.Mark{','} <> Print.Put{V.JBind{x0, x1, x2, x3}} <> rest, out)
    case 1n+less Con{Print.Put{V.JPair{k, v, V.JNil{}}}, rest}:
      loop_same(less, Print.Put{v} <> rest, SCon{':', Print.quote.onto(k, out)})
    case 1n+less Con{Print.Put{V.JPair{k, v, V.JNull{}}}, rest}:
      loop_same(less, Print.Put{v} <> Print.Mark{','} <> Print.Put{V.JNull{}} <> rest, SCon{':', Print.quote.onto(k,
        out)})
    case 1n+less Con{Print.Put{V.JPair{k, v, V.JBool{x0}}}, rest}:
      loop_same(less, Print.Put{v} <> Print.Mark{','} <> Print.Put{V.JBool{x0}} <> rest, SCon{':', Print.quote.onto(k,
        out)})
    case 1n+less Con{Print.Put{V.JPair{k, v, V.JNum{x0}}}, rest}:
      loop_same(less, Print.Put{v} <> Print.Mark{','} <> Print.Put{V.JNum{x0}} <> rest, SCon{':', Print.quote.onto(k,
        out)})
    case 1n+less Con{Print.Put{V.JPair{k, v, V.JStr{x0}}}, rest}:
      loop_same(less, Print.Put{v} <> Print.Mark{','} <> Print.Put{V.JStr{x0}} <> rest, SCon{':', Print.quote.onto(k,
        out)})
    case 1n+less Con{Print.Put{V.JPair{k, v, V.JArr{x0}}}, rest}:
      loop_same(less, Print.Put{v} <> Print.Mark{','} <> Print.Put{V.JArr{x0}} <> rest, SCon{':', Print.quote.onto(k,
        out)})
    case 1n+less Con{Print.Put{V.JPair{k, v, V.JObj{x0}}}, rest}:
      loop_same(less, Print.Put{v} <> Print.Mark{','} <> Print.Put{V.JObj{x0}} <> rest, SCon{':', Print.quote.onto(k,
        out)})
    case 1n+less Con{Print.Put{V.JPair{k, v, V.JCons{x0, x1}}}, rest}:
      loop_same(less, Print.Put{v} <> Print.Mark{','} <> Print.Put{V.JCons{x0, x1}} <> rest, SCon{':',
        Print.quote.onto(k, out)})
    case 1n+less Con{Print.Put{V.JPair{k, v, V.JPair{x0, x1, x2}}}, rest}:
      loop_same(less, Print.Put{v} <> Print.Mark{','} <> Print.Put{V.JPair{x0, x1, x2}} <> rest, SCon{':',
        Print.quote.onto(k, out)})
    case 1n+less Con{Print.Put{V.JPair{k, v, V.JSpan{x0, x1}}}, rest}:
      loop_same(less, Print.Put{v} <> Print.Mark{','} <> Print.Put{V.JSpan{x0, x1}} <> rest, SCon{':',
        Print.quote.onto(k, out)})
    case 1n+less Con{Print.Put{V.JPair{k, v, V.JBind{x0, x1, x2, x3}}}, rest}:
      loop_same(less, Print.Put{v} <> Print.Mark{','} <> Print.Put{V.JBind{x0, x1, x2, x3}} <> rest, SCon{':',
        Print.quote.onto(k, out)})
    case 1n+less Con{Print.Put{V.JBind{src, n, v, V.JNil{}}}, rest}:
      loop_same(less, Print.Put{v} <> rest, SCon{':', Print.quote.span(src, n, out)})
    case 1n+less Con{Print.Put{V.JBind{src, n, v, V.JNull{}}}, rest}:
      loop_same(less, Print.Put{v} <> Print.Mark{','} <> Print.Put{V.JNull{}} <> rest, SCon{':', Print.quote.span(src,
        n, out)})
    case 1n+less Con{Print.Put{V.JBind{src, n, v, V.JBool{x0}}}, rest}:
      loop_same(less, Print.Put{v} <> Print.Mark{','} <> Print.Put{V.JBool{x0}} <> rest, SCon{':',
        Print.quote.span(src, n, out)})
    case 1n+less Con{Print.Put{V.JBind{src, n, v, V.JNum{x0}}}, rest}:
      loop_same(less, Print.Put{v} <> Print.Mark{','} <> Print.Put{V.JNum{x0}} <> rest, SCon{':',
        Print.quote.span(src, n, out)})
    case 1n+less Con{Print.Put{V.JBind{src, n, v, V.JStr{x0}}}, rest}:
      loop_same(less, Print.Put{v} <> Print.Mark{','} <> Print.Put{V.JStr{x0}} <> rest, SCon{':',
        Print.quote.span(src, n, out)})
    case 1n+less Con{Print.Put{V.JBind{src, n, v, V.JArr{x0}}}, rest}:
      loop_same(less, Print.Put{v} <> Print.Mark{','} <> Print.Put{V.JArr{x0}} <> rest, SCon{':',
        Print.quote.span(src, n, out)})
    case 1n+less Con{Print.Put{V.JBind{src, n, v, V.JObj{x0}}}, rest}:
      loop_same(less, Print.Put{v} <> Print.Mark{','} <> Print.Put{V.JObj{x0}} <> rest, SCon{':',
        Print.quote.span(src, n, out)})
    case 1n+less Con{Print.Put{V.JBind{src, n, v, V.JCons{x0, x1}}}, rest}:
      loop_same(less, Print.Put{v} <> Print.Mark{','} <> Print.Put{V.JCons{x0, x1}} <> rest, SCon{':',
        Print.quote.span(src, n, out)})
    case 1n+less Con{Print.Put{V.JBind{src, n, v, V.JPair{x0, x1, x2}}}, rest}:
      loop_same(less, Print.Put{v} <> Print.Mark{','} <> Print.Put{V.JPair{x0, x1, x2}} <> rest, SCon{':',
        Print.quote.span(src, n, out)})
    case 1n+less Con{Print.Put{V.JBind{src, n, v, V.JSpan{x0, x1}}}, rest}:
      loop_same(less, Print.Put{v} <> Print.Mark{','} <> Print.Put{V.JSpan{x0, x1}} <> rest, SCon{':',
        Print.quote.span(src, n, out)})
    case 1n+less Con{Print.Put{V.JBind{src, n, v, V.JBind{x0, x1, x2, x3}}}, rest}:
      loop_same(less, Print.Put{v} <> Print.Mark{','} <> Print.Put{V.JBind{x0, x1, x2, x3}} <> rest, SCon{':',
        Print.quote.span(src, n, out)})
    case 1n+less Con{Print.Put{V.JNull{}}, rest}:
      loop_same(less, rest, Print.print.onto(V.JNull{}, out))
    case 1n+less Con{Print.Put{V.JBool{True{}}}, rest}:
      loop_same(less, rest, Print.print.onto(V.JBool{True{}}, out))
    case 1n+less Con{Print.Put{V.JBool{False{}}}, rest}:
      loop_same(less, rest, Print.print.onto(V.JBool{False{}}, out))
    case 1n+less Con{Print.Put{V.JNum{raw}}, rest}:
      loop_same(less, rest, Print.print.onto(V.JNum{raw}, out))
    case 1n+less Con{Print.Put{V.JStr{s}}, rest}:
      loop_same(less, rest, Print.print.onto(V.JStr{s}, out))
    case 1n+less Con{Print.Put{V.JNil{}}, rest}:
      loop_same(less, rest, Print.print.onto(V.JNil{}, out))
    case 1n+less Con{Print.Put{V.JSpan{src, n}}, rest}:
      loop_same(less, rest, Print.print.onto(V.JSpan{src, n}, out))

# levels of nesting or the loop, what is written is the same
law down_same:
  for +fuel: Nat
  for +deep: Nat
  for +val: V.Json
  for +out: String
  {Print.print.down(fuel, deep, val, out) == Print.print.onto(val, out) : String}

# an array's or object's cells, by the loop from nothing
def looped(
  +fuel: Nat,
  +cells: V.Json,
  +out: String
) -> {Print.print.loop(fuel, [Print.Put{cells}], out) == Print.print.onto(cells, out) : String}:
  loop_same(fuel, [Print.Put{cells}], out)

# a value, then a comma, then the rest
def then(
  +fuel: Nat,
  +deep: Nat,
  +rest: V.Json,
  +got: String,
  +want: String,
  +same: {got == want : String},
  next: {Print.print.down(fuel, deep, rest, SCon{',', got}) == Print.print.onto(rest, SCon{',', got}) : String}
) -> {Print.print.down(fuel, deep, rest, SCon{',', got}) == Print.print.onto(rest, SCon{',', want}) : String}:
  Equal.trans(String, Print.print.down(fuel, deep, rest, SCon{',', got}), Print.print.onto(rest, SCon{',', got}),
    Print.print.onto(rest, SCon{',', want}), next,
    Equal.cong(String, String, x => Print.print.onto(rest, SCon{',', x}), got, want, same))

# by the value
def down_same(fuel, deep, val, out):
  match deep val:
    case 0n V.JArr{items}:
      Equal.cong(String, String, x => SCon{']', x},
        Print.print.loop(fuel, [Print.Put{items}], SCon{'[', out}),
        Print.print.onto(items, SCon{'[', out}), looped(fuel, items, SCon{'[', out}))
    case 0n V.JObj{pairs}:
      Equal.cong(String, String, x => SCon{'}', x},
        Print.print.loop(fuel, [Print.Put{pairs}], SCon{'{', out}),
        Print.print.onto(pairs, SCon{'{', out}), looped(fuel, pairs, SCon{'{', out}))
    case 1n+less V.JArr{items}:
      Equal.cong(String, String, x => SCon{']', x}, Print.print.down(fuel, less, items, SCon{'[', out}),
        Print.print.onto(items, SCon{'[', out}), down_same(fuel, less, items, SCon{'[', out}))
    case 1n+less V.JObj{pairs}:
      Equal.cong(String, String, x => SCon{'}', x}, Print.print.down(fuel, less, pairs, SCon{'{', out}),
        Print.print.onto(pairs, SCon{'{', out}), down_same(fuel, less, pairs, SCon{'{', out}))
    case 0n V.JCons{h, V.JNil{}}:
      down_same(fuel, 0n, h, out)
    case 0n V.JCons{h, V.JNull{}}:
      +first = {out : String}
      then(fuel, 0n, V.JNull{}, Print.print.down(fuel, 0n, h, first), Print.print.onto(h, first),
        down_same(fuel, 0n, h, first), down_same(fuel, 0n, V.JNull{}, SCon{',', Print.print.down(fuel, 0n, h, first)}))
    case 0n V.JCons{h, V.JBool{x0}}:
      +first = {out : String}
      then(fuel, 0n, V.JBool{x0}, Print.print.down(fuel, 0n, h, first), Print.print.onto(h, first),
        down_same(fuel, 0n, h, first), down_same(fuel, 0n, V.JBool{x0}, SCon{',', Print.print.down(fuel, 0n, h,
          first)}))
    case 0n V.JCons{h, V.JNum{x0}}:
      +first = {out : String}
      then(fuel, 0n, V.JNum{x0}, Print.print.down(fuel, 0n, h, first), Print.print.onto(h, first),
        down_same(fuel, 0n, h, first), down_same(fuel, 0n, V.JNum{x0}, SCon{',', Print.print.down(fuel, 0n, h, first)}))
    case 0n V.JCons{h, V.JStr{x0}}:
      +first = {out : String}
      then(fuel, 0n, V.JStr{x0}, Print.print.down(fuel, 0n, h, first), Print.print.onto(h, first),
        down_same(fuel, 0n, h, first), down_same(fuel, 0n, V.JStr{x0}, SCon{',', Print.print.down(fuel, 0n, h, first)}))
    case 0n V.JCons{h, V.JArr{x0}}:
      +first = {out : String}
      then(fuel, 0n, V.JArr{x0}, Print.print.down(fuel, 0n, h, first), Print.print.onto(h, first),
        down_same(fuel, 0n, h, first), down_same(fuel, 0n, V.JArr{x0}, SCon{',', Print.print.down(fuel, 0n, h, first)}))
    case 0n V.JCons{h, V.JObj{x0}}:
      +first = {out : String}
      then(fuel, 0n, V.JObj{x0}, Print.print.down(fuel, 0n, h, first), Print.print.onto(h, first),
        down_same(fuel, 0n, h, first), down_same(fuel, 0n, V.JObj{x0}, SCon{',', Print.print.down(fuel, 0n, h, first)}))
    case 0n V.JCons{h, V.JCons{x0, x1}}:
      +first = {out : String}
      then(fuel, 0n, V.JCons{x0, x1}, Print.print.down(fuel, 0n, h, first), Print.print.onto(h, first),
        down_same(fuel, 0n, h, first), down_same(fuel, 0n, V.JCons{x0, x1}, SCon{',', Print.print.down(fuel, 0n, h,
          first)}))
    case 0n V.JCons{h, V.JPair{x0, x1, x2}}:
      +first = {out : String}
      then(fuel, 0n, V.JPair{x0, x1, x2}, Print.print.down(fuel, 0n, h, first), Print.print.onto(h, first),
        down_same(fuel, 0n, h, first), down_same(fuel, 0n, V.JPair{x0, x1, x2}, SCon{',', Print.print.down(fuel, 0n,
          h, first)}))
    case 0n V.JCons{h, V.JSpan{x0, x1}}:
      +first = {out : String}
      then(fuel, 0n, V.JSpan{x0, x1}, Print.print.down(fuel, 0n, h, first), Print.print.onto(h, first),
        down_same(fuel, 0n, h, first), down_same(fuel, 0n, V.JSpan{x0, x1}, SCon{',', Print.print.down(fuel, 0n, h,
          first)}))
    case 0n V.JCons{h, V.JBind{x0, x1, x2, x3}}:
      +first = {out : String}
      then(fuel, 0n, V.JBind{x0, x1, x2, x3}, Print.print.down(fuel, 0n, h, first), Print.print.onto(h, first),
        down_same(fuel, 0n, h, first), down_same(fuel, 0n, V.JBind{x0, x1, x2, x3}, SCon{',', Print.print.down(fuel,
          0n, h, first)}))
    case 0n V.JPair{k, v, V.JNil{}}:
      down_same(fuel, 0n, v, SCon{':', Print.quote.onto(k, out)})
    case 0n V.JPair{k, v, V.JNull{}}:
      +first = {SCon{':', Print.quote.onto(k, out)} : String}
      then(fuel, 0n, V.JNull{}, Print.print.down(fuel, 0n, v, first), Print.print.onto(v, first),
        down_same(fuel, 0n, v, first), down_same(fuel, 0n, V.JNull{}, SCon{',', Print.print.down(fuel, 0n, v, first)}))
    case 0n V.JPair{k, v, V.JBool{x0}}:
      +first = {SCon{':', Print.quote.onto(k, out)} : String}
      then(fuel, 0n, V.JBool{x0}, Print.print.down(fuel, 0n, v, first), Print.print.onto(v, first),
        down_same(fuel, 0n, v, first), down_same(fuel, 0n, V.JBool{x0}, SCon{',', Print.print.down(fuel, 0n, v,
          first)}))
    case 0n V.JPair{k, v, V.JNum{x0}}:
      +first = {SCon{':', Print.quote.onto(k, out)} : String}
      then(fuel, 0n, V.JNum{x0}, Print.print.down(fuel, 0n, v, first), Print.print.onto(v, first),
        down_same(fuel, 0n, v, first), down_same(fuel, 0n, V.JNum{x0}, SCon{',', Print.print.down(fuel, 0n, v, first)}))
    case 0n V.JPair{k, v, V.JStr{x0}}:
      +first = {SCon{':', Print.quote.onto(k, out)} : String}
      then(fuel, 0n, V.JStr{x0}, Print.print.down(fuel, 0n, v, first), Print.print.onto(v, first),
        down_same(fuel, 0n, v, first), down_same(fuel, 0n, V.JStr{x0}, SCon{',', Print.print.down(fuel, 0n, v, first)}))
    case 0n V.JPair{k, v, V.JArr{x0}}:
      +first = {SCon{':', Print.quote.onto(k, out)} : String}
      then(fuel, 0n, V.JArr{x0}, Print.print.down(fuel, 0n, v, first), Print.print.onto(v, first),
        down_same(fuel, 0n, v, first), down_same(fuel, 0n, V.JArr{x0}, SCon{',', Print.print.down(fuel, 0n, v, first)}))
    case 0n V.JPair{k, v, V.JObj{x0}}:
      +first = {SCon{':', Print.quote.onto(k, out)} : String}
      then(fuel, 0n, V.JObj{x0}, Print.print.down(fuel, 0n, v, first), Print.print.onto(v, first),
        down_same(fuel, 0n, v, first), down_same(fuel, 0n, V.JObj{x0}, SCon{',', Print.print.down(fuel, 0n, v, first)}))
    case 0n V.JPair{k, v, V.JCons{x0, x1}}:
      +first = {SCon{':', Print.quote.onto(k, out)} : String}
      then(fuel, 0n, V.JCons{x0, x1}, Print.print.down(fuel, 0n, v, first), Print.print.onto(v, first),
        down_same(fuel, 0n, v, first), down_same(fuel, 0n, V.JCons{x0, x1}, SCon{',', Print.print.down(fuel, 0n, v,
          first)}))
    case 0n V.JPair{k, v, V.JPair{x0, x1, x2}}:
      +first = {SCon{':', Print.quote.onto(k, out)} : String}
      then(fuel, 0n, V.JPair{x0, x1, x2}, Print.print.down(fuel, 0n, v, first), Print.print.onto(v, first),
        down_same(fuel, 0n, v, first), down_same(fuel, 0n, V.JPair{x0, x1, x2}, SCon{',', Print.print.down(fuel, 0n,
          v, first)}))
    case 0n V.JPair{k, v, V.JSpan{x0, x1}}:
      +first = {SCon{':', Print.quote.onto(k, out)} : String}
      then(fuel, 0n, V.JSpan{x0, x1}, Print.print.down(fuel, 0n, v, first), Print.print.onto(v, first),
        down_same(fuel, 0n, v, first), down_same(fuel, 0n, V.JSpan{x0, x1}, SCon{',', Print.print.down(fuel, 0n, v,
          first)}))
    case 0n V.JPair{k, v, V.JBind{x0, x1, x2, x3}}:
      +first = {SCon{':', Print.quote.onto(k, out)} : String}
      then(fuel, 0n, V.JBind{x0, x1, x2, x3}, Print.print.down(fuel, 0n, v, first), Print.print.onto(v, first),
        down_same(fuel, 0n, v, first), down_same(fuel, 0n, V.JBind{x0, x1, x2, x3}, SCon{',', Print.print.down(fuel,
          0n, v, first)}))
    case 0n V.JBind{src, n, v, V.JNil{}}:
      down_same(fuel, 0n, v, SCon{':', Print.quote.span(src, n, out)})
    case 0n V.JBind{src, n, v, V.JNull{}}:
      +first = {SCon{':', Print.quote.span(src, n, out)} : String}
      then(fuel, 0n, V.JNull{}, Print.print.down(fuel, 0n, v, first), Print.print.onto(v, first),
        down_same(fuel, 0n, v, first), down_same(fuel, 0n, V.JNull{}, SCon{',', Print.print.down(fuel, 0n, v, first)}))
    case 0n V.JBind{src, n, v, V.JBool{x0}}:
      +first = {SCon{':', Print.quote.span(src, n, out)} : String}
      then(fuel, 0n, V.JBool{x0}, Print.print.down(fuel, 0n, v, first), Print.print.onto(v, first),
        down_same(fuel, 0n, v, first), down_same(fuel, 0n, V.JBool{x0}, SCon{',', Print.print.down(fuel, 0n, v,
          first)}))
    case 0n V.JBind{src, n, v, V.JNum{x0}}:
      +first = {SCon{':', Print.quote.span(src, n, out)} : String}
      then(fuel, 0n, V.JNum{x0}, Print.print.down(fuel, 0n, v, first), Print.print.onto(v, first),
        down_same(fuel, 0n, v, first), down_same(fuel, 0n, V.JNum{x0}, SCon{',', Print.print.down(fuel, 0n, v, first)}))
    case 0n V.JBind{src, n, v, V.JStr{x0}}:
      +first = {SCon{':', Print.quote.span(src, n, out)} : String}
      then(fuel, 0n, V.JStr{x0}, Print.print.down(fuel, 0n, v, first), Print.print.onto(v, first),
        down_same(fuel, 0n, v, first), down_same(fuel, 0n, V.JStr{x0}, SCon{',', Print.print.down(fuel, 0n, v, first)}))
    case 0n V.JBind{src, n, v, V.JArr{x0}}:
      +first = {SCon{':', Print.quote.span(src, n, out)} : String}
      then(fuel, 0n, V.JArr{x0}, Print.print.down(fuel, 0n, v, first), Print.print.onto(v, first),
        down_same(fuel, 0n, v, first), down_same(fuel, 0n, V.JArr{x0}, SCon{',', Print.print.down(fuel, 0n, v, first)}))
    case 0n V.JBind{src, n, v, V.JObj{x0}}:
      +first = {SCon{':', Print.quote.span(src, n, out)} : String}
      then(fuel, 0n, V.JObj{x0}, Print.print.down(fuel, 0n, v, first), Print.print.onto(v, first),
        down_same(fuel, 0n, v, first), down_same(fuel, 0n, V.JObj{x0}, SCon{',', Print.print.down(fuel, 0n, v, first)}))
    case 0n V.JBind{src, n, v, V.JCons{x0, x1}}:
      +first = {SCon{':', Print.quote.span(src, n, out)} : String}
      then(fuel, 0n, V.JCons{x0, x1}, Print.print.down(fuel, 0n, v, first), Print.print.onto(v, first),
        down_same(fuel, 0n, v, first), down_same(fuel, 0n, V.JCons{x0, x1}, SCon{',', Print.print.down(fuel, 0n, v,
          first)}))
    case 0n V.JBind{src, n, v, V.JPair{x0, x1, x2}}:
      +first = {SCon{':', Print.quote.span(src, n, out)} : String}
      then(fuel, 0n, V.JPair{x0, x1, x2}, Print.print.down(fuel, 0n, v, first), Print.print.onto(v, first),
        down_same(fuel, 0n, v, first), down_same(fuel, 0n, V.JPair{x0, x1, x2}, SCon{',', Print.print.down(fuel, 0n,
          v, first)}))
    case 0n V.JBind{src, n, v, V.JSpan{x0, x1}}:
      +first = {SCon{':', Print.quote.span(src, n, out)} : String}
      then(fuel, 0n, V.JSpan{x0, x1}, Print.print.down(fuel, 0n, v, first), Print.print.onto(v, first),
        down_same(fuel, 0n, v, first), down_same(fuel, 0n, V.JSpan{x0, x1}, SCon{',', Print.print.down(fuel, 0n, v,
          first)}))
    case 0n V.JBind{src, n, v, V.JBind{x0, x1, x2, x3}}:
      +first = {SCon{':', Print.quote.span(src, n, out)} : String}
      then(fuel, 0n, V.JBind{x0, x1, x2, x3}, Print.print.down(fuel, 0n, v, first), Print.print.onto(v, first),
        down_same(fuel, 0n, v, first), down_same(fuel, 0n, V.JBind{x0, x1, x2, x3}, SCon{',', Print.print.down(fuel,
          0n, v, first)}))
    case 0n V.JNull{}:
      {==}
    case 0n V.JBool{True{}}:
      {==}
    case 0n V.JBool{False{}}:
      {==}
    case 0n V.JNum{_}:
      {==}
    case 0n V.JStr{_}:
      {==}
    case 0n V.JNil{}:
      {==}
    case 0n V.JSpan{_, _}:
      {==}
    case 1n+less V.JCons{h, V.JNil{}}:
      down_same(fuel, 1n+less, h, out)
    case 1n+less V.JCons{h, V.JNull{}}:
      +first = {out : String}
      then(fuel, 1n+less, V.JNull{}, Print.print.down(fuel, 1n+less, h, first), Print.print.onto(h, first),
        down_same(fuel, 1n+less, h, first), down_same(fuel, 1n+less, V.JNull{}, SCon{',', Print.print.down(fuel,
          1n+less, h, first)}))
    case 1n+less V.JCons{h, V.JBool{x0}}:
      +first = {out : String}
      then(fuel, 1n+less, V.JBool{x0}, Print.print.down(fuel, 1n+less, h, first), Print.print.onto(h, first),
        down_same(fuel, 1n+less, h, first), down_same(fuel, 1n+less, V.JBool{x0}, SCon{',', Print.print.down(fuel,
          1n+less, h, first)}))
    case 1n+less V.JCons{h, V.JNum{x0}}:
      +first = {out : String}
      then(fuel, 1n+less, V.JNum{x0}, Print.print.down(fuel, 1n+less, h, first), Print.print.onto(h, first),
        down_same(fuel, 1n+less, h, first), down_same(fuel, 1n+less, V.JNum{x0}, SCon{',', Print.print.down(fuel,
          1n+less, h, first)}))
    case 1n+less V.JCons{h, V.JStr{x0}}:
      +first = {out : String}
      then(fuel, 1n+less, V.JStr{x0}, Print.print.down(fuel, 1n+less, h, first), Print.print.onto(h, first),
        down_same(fuel, 1n+less, h, first), down_same(fuel, 1n+less, V.JStr{x0}, SCon{',', Print.print.down(fuel,
          1n+less, h, first)}))
    case 1n+less V.JCons{h, V.JArr{x0}}:
      +first = {out : String}
      then(fuel, 1n+less, V.JArr{x0}, Print.print.down(fuel, 1n+less, h, first), Print.print.onto(h, first),
        down_same(fuel, 1n+less, h, first), down_same(fuel, 1n+less, V.JArr{x0}, SCon{',', Print.print.down(fuel,
          1n+less, h, first)}))
    case 1n+less V.JCons{h, V.JObj{x0}}:
      +first = {out : String}
      then(fuel, 1n+less, V.JObj{x0}, Print.print.down(fuel, 1n+less, h, first), Print.print.onto(h, first),
        down_same(fuel, 1n+less, h, first), down_same(fuel, 1n+less, V.JObj{x0}, SCon{',', Print.print.down(fuel,
          1n+less, h, first)}))
    case 1n+less V.JCons{h, V.JCons{x0, x1}}:
      +first = {out : String}
      then(fuel, 1n+less, V.JCons{x0, x1}, Print.print.down(fuel, 1n+less, h, first), Print.print.onto(h, first),
        down_same(fuel, 1n+less, h, first), down_same(fuel, 1n+less, V.JCons{x0, x1}, SCon{',', Print.print.down(fuel,
          1n+less, h, first)}))
    case 1n+less V.JCons{h, V.JPair{x0, x1, x2}}:
      +first = {out : String}
      then(fuel, 1n+less, V.JPair{x0, x1, x2}, Print.print.down(fuel, 1n+less, h, first), Print.print.onto(h, first),
        down_same(fuel, 1n+less, h, first), down_same(fuel, 1n+less, V.JPair{x0, x1, x2}, SCon{',',
          Print.print.down(fuel, 1n+less, h, first)}))
    case 1n+less V.JCons{h, V.JSpan{x0, x1}}:
      +first = {out : String}
      then(fuel, 1n+less, V.JSpan{x0, x1}, Print.print.down(fuel, 1n+less, h, first), Print.print.onto(h, first),
        down_same(fuel, 1n+less, h, first), down_same(fuel, 1n+less, V.JSpan{x0, x1}, SCon{',', Print.print.down(fuel,
          1n+less, h, first)}))
    case 1n+less V.JCons{h, V.JBind{x0, x1, x2, x3}}:
      +first = {out : String}
      then(fuel, 1n+less, V.JBind{x0, x1, x2, x3}, Print.print.down(fuel, 1n+less, h, first), Print.print.onto(h,
        first),
        down_same(fuel, 1n+less, h, first), down_same(fuel, 1n+less, V.JBind{x0, x1, x2, x3}, SCon{',',
          Print.print.down(fuel, 1n+less, h, first)}))
    case 1n+less V.JPair{k, v, V.JNil{}}:
      down_same(fuel, 1n+less, v, SCon{':', Print.quote.onto(k, out)})
    case 1n+less V.JPair{k, v, V.JNull{}}:
      +first = {SCon{':', Print.quote.onto(k, out)} : String}
      then(fuel, 1n+less, V.JNull{}, Print.print.down(fuel, 1n+less, v, first), Print.print.onto(v, first),
        down_same(fuel, 1n+less, v, first), down_same(fuel, 1n+less, V.JNull{}, SCon{',', Print.print.down(fuel,
          1n+less, v, first)}))
    case 1n+less V.JPair{k, v, V.JBool{x0}}:
      +first = {SCon{':', Print.quote.onto(k, out)} : String}
      then(fuel, 1n+less, V.JBool{x0}, Print.print.down(fuel, 1n+less, v, first), Print.print.onto(v, first),
        down_same(fuel, 1n+less, v, first), down_same(fuel, 1n+less, V.JBool{x0}, SCon{',', Print.print.down(fuel,
          1n+less, v, first)}))
    case 1n+less V.JPair{k, v, V.JNum{x0}}:
      +first = {SCon{':', Print.quote.onto(k, out)} : String}
      then(fuel, 1n+less, V.JNum{x0}, Print.print.down(fuel, 1n+less, v, first), Print.print.onto(v, first),
        down_same(fuel, 1n+less, v, first), down_same(fuel, 1n+less, V.JNum{x0}, SCon{',', Print.print.down(fuel,
          1n+less, v, first)}))
    case 1n+less V.JPair{k, v, V.JStr{x0}}:
      +first = {SCon{':', Print.quote.onto(k, out)} : String}
      then(fuel, 1n+less, V.JStr{x0}, Print.print.down(fuel, 1n+less, v, first), Print.print.onto(v, first),
        down_same(fuel, 1n+less, v, first), down_same(fuel, 1n+less, V.JStr{x0}, SCon{',', Print.print.down(fuel,
          1n+less, v, first)}))
    case 1n+less V.JPair{k, v, V.JArr{x0}}:
      +first = {SCon{':', Print.quote.onto(k, out)} : String}
      then(fuel, 1n+less, V.JArr{x0}, Print.print.down(fuel, 1n+less, v, first), Print.print.onto(v, first),
        down_same(fuel, 1n+less, v, first), down_same(fuel, 1n+less, V.JArr{x0}, SCon{',', Print.print.down(fuel,
          1n+less, v, first)}))
    case 1n+less V.JPair{k, v, V.JObj{x0}}:
      +first = {SCon{':', Print.quote.onto(k, out)} : String}
      then(fuel, 1n+less, V.JObj{x0}, Print.print.down(fuel, 1n+less, v, first), Print.print.onto(v, first),
        down_same(fuel, 1n+less, v, first), down_same(fuel, 1n+less, V.JObj{x0}, SCon{',', Print.print.down(fuel,
          1n+less, v, first)}))
    case 1n+less V.JPair{k, v, V.JCons{x0, x1}}:
      +first = {SCon{':', Print.quote.onto(k, out)} : String}
      then(fuel, 1n+less, V.JCons{x0, x1}, Print.print.down(fuel, 1n+less, v, first), Print.print.onto(v, first),
        down_same(fuel, 1n+less, v, first), down_same(fuel, 1n+less, V.JCons{x0, x1}, SCon{',', Print.print.down(fuel,
          1n+less, v, first)}))
    case 1n+less V.JPair{k, v, V.JPair{x0, x1, x2}}:
      +first = {SCon{':', Print.quote.onto(k, out)} : String}
      then(fuel, 1n+less, V.JPair{x0, x1, x2}, Print.print.down(fuel, 1n+less, v, first), Print.print.onto(v, first),
        down_same(fuel, 1n+less, v, first), down_same(fuel, 1n+less, V.JPair{x0, x1, x2}, SCon{',',
          Print.print.down(fuel, 1n+less, v, first)}))
    case 1n+less V.JPair{k, v, V.JSpan{x0, x1}}:
      +first = {SCon{':', Print.quote.onto(k, out)} : String}
      then(fuel, 1n+less, V.JSpan{x0, x1}, Print.print.down(fuel, 1n+less, v, first), Print.print.onto(v, first),
        down_same(fuel, 1n+less, v, first), down_same(fuel, 1n+less, V.JSpan{x0, x1}, SCon{',', Print.print.down(fuel,
          1n+less, v, first)}))
    case 1n+less V.JPair{k, v, V.JBind{x0, x1, x2, x3}}:
      +first = {SCon{':', Print.quote.onto(k, out)} : String}
      then(fuel, 1n+less, V.JBind{x0, x1, x2, x3}, Print.print.down(fuel, 1n+less, v, first), Print.print.onto(v,
        first),
        down_same(fuel, 1n+less, v, first), down_same(fuel, 1n+less, V.JBind{x0, x1, x2, x3}, SCon{',',
          Print.print.down(fuel, 1n+less, v, first)}))
    case 1n+less V.JBind{src, n, v, V.JNil{}}:
      down_same(fuel, 1n+less, v, SCon{':', Print.quote.span(src, n, out)})
    case 1n+less V.JBind{src, n, v, V.JNull{}}:
      +first = {SCon{':', Print.quote.span(src, n, out)} : String}
      then(fuel, 1n+less, V.JNull{}, Print.print.down(fuel, 1n+less, v, first), Print.print.onto(v, first),
        down_same(fuel, 1n+less, v, first), down_same(fuel, 1n+less, V.JNull{}, SCon{',', Print.print.down(fuel,
          1n+less, v, first)}))
    case 1n+less V.JBind{src, n, v, V.JBool{x0}}:
      +first = {SCon{':', Print.quote.span(src, n, out)} : String}
      then(fuel, 1n+less, V.JBool{x0}, Print.print.down(fuel, 1n+less, v, first), Print.print.onto(v, first),
        down_same(fuel, 1n+less, v, first), down_same(fuel, 1n+less, V.JBool{x0}, SCon{',', Print.print.down(fuel,
          1n+less, v, first)}))
    case 1n+less V.JBind{src, n, v, V.JNum{x0}}:
      +first = {SCon{':', Print.quote.span(src, n, out)} : String}
      then(fuel, 1n+less, V.JNum{x0}, Print.print.down(fuel, 1n+less, v, first), Print.print.onto(v, first),
        down_same(fuel, 1n+less, v, first), down_same(fuel, 1n+less, V.JNum{x0}, SCon{',', Print.print.down(fuel,
          1n+less, v, first)}))
    case 1n+less V.JBind{src, n, v, V.JStr{x0}}:
      +first = {SCon{':', Print.quote.span(src, n, out)} : String}
      then(fuel, 1n+less, V.JStr{x0}, Print.print.down(fuel, 1n+less, v, first), Print.print.onto(v, first),
        down_same(fuel, 1n+less, v, first), down_same(fuel, 1n+less, V.JStr{x0}, SCon{',', Print.print.down(fuel,
          1n+less, v, first)}))
    case 1n+less V.JBind{src, n, v, V.JArr{x0}}:
      +first = {SCon{':', Print.quote.span(src, n, out)} : String}
      then(fuel, 1n+less, V.JArr{x0}, Print.print.down(fuel, 1n+less, v, first), Print.print.onto(v, first),
        down_same(fuel, 1n+less, v, first), down_same(fuel, 1n+less, V.JArr{x0}, SCon{',', Print.print.down(fuel,
          1n+less, v, first)}))
    case 1n+less V.JBind{src, n, v, V.JObj{x0}}:
      +first = {SCon{':', Print.quote.span(src, n, out)} : String}
      then(fuel, 1n+less, V.JObj{x0}, Print.print.down(fuel, 1n+less, v, first), Print.print.onto(v, first),
        down_same(fuel, 1n+less, v, first), down_same(fuel, 1n+less, V.JObj{x0}, SCon{',', Print.print.down(fuel,
          1n+less, v, first)}))
    case 1n+less V.JBind{src, n, v, V.JCons{x0, x1}}:
      +first = {SCon{':', Print.quote.span(src, n, out)} : String}
      then(fuel, 1n+less, V.JCons{x0, x1}, Print.print.down(fuel, 1n+less, v, first), Print.print.onto(v, first),
        down_same(fuel, 1n+less, v, first), down_same(fuel, 1n+less, V.JCons{x0, x1}, SCon{',', Print.print.down(fuel,
          1n+less, v, first)}))
    case 1n+less V.JBind{src, n, v, V.JPair{x0, x1, x2}}:
      +first = {SCon{':', Print.quote.span(src, n, out)} : String}
      then(fuel, 1n+less, V.JPair{x0, x1, x2}, Print.print.down(fuel, 1n+less, v, first), Print.print.onto(v, first),
        down_same(fuel, 1n+less, v, first), down_same(fuel, 1n+less, V.JPair{x0, x1, x2}, SCon{',',
          Print.print.down(fuel, 1n+less, v, first)}))
    case 1n+less V.JBind{src, n, v, V.JSpan{x0, x1}}:
      +first = {SCon{':', Print.quote.span(src, n, out)} : String}
      then(fuel, 1n+less, V.JSpan{x0, x1}, Print.print.down(fuel, 1n+less, v, first), Print.print.onto(v, first),
        down_same(fuel, 1n+less, v, first), down_same(fuel, 1n+less, V.JSpan{x0, x1}, SCon{',', Print.print.down(fuel,
          1n+less, v, first)}))
    case 1n+less V.JBind{src, n, v, V.JBind{x0, x1, x2, x3}}:
      +first = {SCon{':', Print.quote.span(src, n, out)} : String}
      then(fuel, 1n+less, V.JBind{x0, x1, x2, x3}, Print.print.down(fuel, 1n+less, v, first), Print.print.onto(v,
        first),
        down_same(fuel, 1n+less, v, first), down_same(fuel, 1n+less, V.JBind{x0, x1, x2, x3}, SCon{',',
          Print.print.down(fuel, 1n+less, v, first)}))
    case 1n+less V.JNull{}:
      {==}
    case 1n+less V.JBool{True{}}:
      {==}
    case 1n+less V.JBool{False{}}:
      {==}
    case 1n+less V.JNum{_}:
      {==}
    case 1n+less V.JStr{_}:
      {==}
    case 1n+less V.JNil{}:
      {==}
    case 1n+less V.JSpan{_, _}:
      {==}
