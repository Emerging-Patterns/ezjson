# src/value: a JSON value. Null, bool, number, string, array, and object.
# An array is a JArr of JCons cells ending in JNil; an object is a JObj of
# JPair cells ending in JNil. A number keeps its source text.
import Base
import ./lazy.bend as Lazy

# a JSON value; JNil, JCons and JPair are the cells of arrays and objects.
# JSpan and JBind are the same string and key, given as the first `n` chars of
# a longer text.
type Json is Data:
  JNull{}
  JBool{b: Bool}
  JNum{raw: String}
  JStr{s: String}
  JArr{items: Json}
  JObj{pairs: Json}
  JNil{}
  JCons{head: Json, tail: Json}
  JPair{key: String, val: Json, rest: Json}
  JSpan{src: String, n: U32}
  JBind{src: String, n: U32, val: Json, rest: Json}

# where a scan of a JSON number is
type Num is Data:
  NStart{}
  NInt{}
  NZero{}
  NDig{}
  NDot{}
  NFrac{}
  NExp{}
  NExpN{}
  NExpD{}
  NBad{}

# the first `nn` chars of `src` as their own string
def span.str(src: String, +nn: U32, zero: Bool) -> String:
  match src zero:
    case s True{}:
      ""
    case SNil{} False{}:
      ""
    case SCon{h, t} False{}:
      SCon{h, span.str(t, U32.sub(nn, 1), U32.is_zero(U32.sub(nn, 1)))}

# the first `nn` chars of `src`, reversed onto `out`
def span.onto(src: String, +nn: U32, zero: Bool, out: String) -> String:
  match src zero:
    case s True{}:
      out
    case SNil{} False{}:
      out
    case SCon{h, t} False{}:
      span.onto(t, U32.sub(nn, 1), U32.is_zero(U32.sub(nn, 1)), SCon{h, out})

# the first `nn` chars of `src` as their own string: span.str, with a tail
# call for each char, so the length of a span is not bounded by the stack
def span.text(src: String, +nn: U32) -> String:
  String.reverse.go(span.onto(src, nn, U32.is_zero(nn), ""), "")

# whether the first `nn` chars of `src` equal `key`, stopping at the first miss.
# A count past the end of `src` covers what there is, as span.str reads it
def span.eq.go(src: String, same: Bool, zero: Bool, key: String, +nn: U32) -> Bool:
  match src same zero key:
    case s False{} zero k:
      False{}
    case s True{} True{} SNil{}:
      True{}
    case s True{} True{} k:
      False{}
    case SCon{+a, as} True{} False{} SCon{+b, bs}:
      span.eq.go(as, Char.is_eq(a, b), U32.is_zero(U32.sub(nn, 1)), bs, U32.sub(nn, 1))
    case SNil{} True{} False{} SNil{}:
      True{}
    case s True{} False{} k:
      False{}

# whether the first `nn` chars of `src` are `key`
def span.eq(+src: String, +nn: U32, +key: String) -> Bool:
  span.eq.go(src, True{}, U32.is_zero(nn), key, nn)

# reverses a chain of JCons or JPair cells onto acc
def reverse(cells: Json, acc: Json) -> Json:
  match cells:
    case JCons{h, t}:
      reverse(t, JCons{h, acc})
    case JPair{k, v, r}:
      reverse(r, JPair{k, v, acc})
    case JBind{src, n, v, r}:
      reverse(r, JBind{src, n, v, acc})
    case _:
      acc

# a list's elements as array cells, reversed onto `acc`
def arr.go(items: List<&2, Json>, acc: Json) -> Json:
  match items:
    case Nil{}:
      acc
    case Con{h, t}:
      arr.go(t, JCons{h, acc})

# an array from a list
def arr(items: List<&2, Json>) -> Json:
  JArr{reverse(arr.go(items, JNil{}), JNil{})}

# a list's elements as array cells, each as `one` writes it, reversed onto `acc`
def arr_of.go(~A: Data, ~one: A -> Json, xs: List<&2, A>, acc: Json) -> Json:
  match xs:
    case Nil{}:
      acc
    case Con{h, t}:
      arr_of.go(~A, ~one, t, JCons{one(h), acc})

# an array from a list, each element as `one` writes it
def arr_of(~A: Data, ~one: A -> Json, xs: List<&2, A>) -> Json:
  JArr{reverse(arr_of.go(~A, ~one, xs, JNil{}), JNil{})}

# a list's pairs as object cells, reversed onto `acc`
def obj.go(pairs: List<&1, String & Json>, acc: Json) -> Json:
  match pairs:
    case Nil{}:
      acc
    case Con{(k, v), t}:
      obj.go(t, JPair{k, v, acc})

# an object from pairs
def obj(pairs: List<&1, String & Json>) -> Json:
  JObj{reverse(obj.go(pairs, JNil{}), JNil{})}

# null
def null() -> Json:
  JNull{}

# a boolean
def bool(flag: Bool) -> Json:
  JBool{flag}

# a string
def str(txt: String) -> Json:
  JStr{txt}

def num.go(raw: String, ok: Bool) -> Json:
  match ok:
    case True{}:
      JNum{raw}
    case False{}:
      JNull{}

def num.ok.digit(+cp: U32) -> Bool:
  Bool.and(U32.is_ge(cp, 48), U32.is_le(cp, 57))

def num.ok.expmark(+cp: U32) -> Bool:
  Bool.or(U32.is_eq(cp, 101), U32.is_eq(cp, 69))

def num.ok.lead(+cp: U32) -> Bool:
  Bool.and(U32.is_ge(cp, 49), U32.is_le(cp, 57))

def num.ok.step.lead(ok: Bool) -> Num:
  match ok:
    case True{}:
      NDig{}
    case False{}:
      NBad{}

def num.ok.step.int.go(+cp: U32, zero: Bool) -> Num:
  match zero:
    case True{}:
      NZero{}
    case False{}:
      num.ok.step.lead(num.ok.lead(cp))

def num.ok.step.int(+cp: U32) -> Num:
  num.ok.step.int.go(cp, U32.is_eq(cp, 48))

def num.ok.step.start.go(+cp: U32, minus: Bool) -> Num:
  match minus:
    case True{}:
      NInt{}
    case False{}:
      num.ok.step.int(cp)

def num.ok.step.start(+cp: U32) -> Num:
  num.ok.step.start.go(cp, U32.is_eq(cp, 45))

def num.ok.step.mark.go(mark: Bool) -> Num:
  match mark:
    case True{}:
      NExp{}
    case False{}:
      NBad{}

def num.ok.step.mark(+cp: U32) -> Num:
  num.ok.step.mark.go(num.ok.expmark(cp))

def num.ok.step.body.digit(more: Bool) -> Num:
  match more:
    case True{}:
      NDig{}
    case False{}:
      NBad{}

def num.ok.step.body.other.go(+cp: U32, dot: Bool) -> Num:
  match dot:
    case True{}:
      NDot{}
    case False{}:
      num.ok.step.mark(cp)

def num.ok.step.body.other(+cp: U32) -> Num:
  num.ok.step.body.other.go(cp, U32.is_eq(cp, 46))

def num.ok.step.body.go(+cp: U32, more: Bool, digit: Bool) -> Num:
  match digit:
    case True{}:
      num.ok.step.body.digit(more)
    case False{}:
      num.ok.step.body.other(cp)

def num.ok.step.body(+cp: U32, more: Bool) -> Num:
  num.ok.step.body.go(cp, more, num.ok.digit(cp))

def num.ok.step.frac.other(+cp: U32, have: Bool) -> Num:
  match have:
    case True{}:
      num.ok.step.mark(cp)
    case False{}:
      NBad{}

def num.ok.step.frac.go(+cp: U32, have: Bool, digit: Bool) -> Num:
  match digit:
    case True{}:
      NFrac{}
    case False{}:
      num.ok.step.frac.other(cp, have)

def num.ok.step.frac(+cp: U32, have: Bool) -> Num:
  num.ok.step.frac.go(cp, have, num.ok.digit(cp))

def num.ok.step.expd.go(digit: Bool) -> Num:
  match digit:
    case True{}:
      NExpD{}
    case False{}:
      NBad{}

def num.ok.step.expd(+cp: U32) -> Num:
  num.ok.step.expd.go(num.ok.digit(cp))

def num.ok.step.exps.minus.go(+cp: U32, minus: Bool) -> Num:
  match minus:
    case True{}:
      NExpN{}
    case False{}:
      num.ok.step.expd(cp)

def num.ok.step.exps.minus(+cp: U32) -> Num:
  num.ok.step.exps.minus.go(cp, U32.is_eq(cp, 45))

def num.ok.step.exps.go(+cp: U32, plus: Bool) -> Num:
  match plus:
    case True{}:
      NExpN{}
    case False{}:
      num.ok.step.exps.minus(cp)

def num.ok.step.exps(+cp: U32) -> Num:
  num.ok.step.exps.go(cp, U32.is_eq(cp, 43))

def num.ok.step(st: Num, +cp: U32) -> Num:
  match st:
    case NStart{}:
      num.ok.step.start(cp)
    case NInt{}:
      num.ok.step.int(cp)
    case NZero{}:
      num.ok.step.body(cp, False{})
    case NDig{}:
      num.ok.step.body(cp, True{})
    case NDot{}:
      num.ok.step.frac(cp, False{})
    case NFrac{}:
      num.ok.step.frac(cp, True{})
    case NExp{}:
      num.ok.step.exps(cp)
    case NExpN{}:
      num.ok.step.expd(cp)
    case NExpD{}:
      num.ok.step.expd(cp)
    case NBad{}:
      NBad{}

def num.ok.done(st: Num) -> Bool:
  match st:
    case NZero{}:
      True{}
    case NDig{}:
      True{}
    case NFrac{}:
      True{}
    case NExpD{}:
      True{}
    case other:
      False{}

def num.ok.go(txt: String, st: Num) -> Bool:
  match txt:
    case SNil{}:
      num.ok.done(st)
    case SCon{c, t}:
      num.ok.go(t, num.ok.step(st, Char.to_u32(c)))

# whether text is a JSON number
def num.ok(txt: String) -> Bool:
  num.ok.go(txt, NStart{})

# a JSON number from its text, or null when that text is not one
def num(+raw: String) -> Json:
  num.go(raw, num.ok(raw))

# character-for-character equality. `String.eq` rebuilds both strings and
# discards the copies; a search only needs the bool. A mismatch stops.
def find.eq.go(left: String, right: String, same: Bool) -> Bool:
  match left right same:
    case SNil{} SNil{} True{}:
      True{}
    case SCon{+x, xs} SCon{+y, ys} True{}:
      find.eq.go(xs, ys, Char.is_eq(x, y))
    case l r s:
      False{}

def find.eq(lhs: String, rhs: String) -> Bool:
  find.eq.go(lhs, rhs, True{})

# the matched value, or the next pair when the key differs
def find.at(rest: Json, +key: String, eq: Bool, vv: Json) -> Json:
  match rest key eq vv:
    case r k True{} val:
      val
    case JPair{k2, v2, r2} k False{} val:
      find.at(r2, k, find.eq(k2, k), v2)
    case JBind{src, n, v2, r2} k False{} val:
      find.at(r2, k, span.eq(src, n, k), v2)
    case r k s val:
      JNull{}

# the value of a key in a chain of pairs; JNull when the key is absent
def find(cells: Json, +key: String) -> Json:
  match cells:
    case JPair{k, v, r}:
      find.at(r, key, find.eq(k, key), v)
    case JBind{src, n, v, r}:
      find.at(r, key, span.eq(src, n, key), v)
    case other:
      JNull{}

# an object's value at a key; JNull when it is not an object or has no such
# key. A repeated key reads as the first value.
def get(val: Json, key: String) -> Json:
  match val:
    case JObj{pairs}:
      find(pairs, key)
    case other:
      JNull{}

# the value of the pair whose key matched, or the next pair when it did not
def lookup.at(rest: Json, +key: String, eq: Bool, vv: Json) -> Maybe<&2, Json>:
  match rest key eq vv:
    case r k True{} val:
      Some{val}
    case JPair{k2, v2, r2} k False{} val:
      lookup.at(r2, k, find.eq(k2, k), v2)
    case JBind{src, n, v2, r2} k False{} val:
      lookup.at(r2, k, span.eq(src, n, k), v2)
    case r k s val:
      None{}

# the value of a key in a chain of pairs, as `find` searches it; none when the
# key is absent
def lookup.go(cells: Json, +key: String) -> Maybe<&2, Json>:
  match cells:
    case JPair{k, v, r}:
      lookup.at(r, key, find.eq(k, key), v)
    case JBind{src, n, v, r}:
      lookup.at(r, key, span.eq(src, n, key), v)
    case other:
      None{}

# an object's value at a key; none when it is not an object or has no such
# key. A repeated key reads as the first value.
def lookup(val: Json, key: String) -> Maybe<&2, Json>:
  match val:
    case JObj{pairs}:
      lookup.go(pairs, key)
    case other:
      None{}

# an object's value at a key, or `other` when it is not an object or has no
# such key
def get_or(val: Json, key: String, other: Json) -> Json:
  Maybe.default(&2, Json, lookup(val, key), other)

def at.go(cells: Json, +idx: U32) -> Json:
  match cells:
    case JCons{h, t}:
      Lazy.stop(Json, U32.is_zero(idx), h, _u => at.go(t, U32.sub(idx, 1)))
    case other:
      JNull{}

# an array's item at an index; JNull when it is not an array or has none
def at(val: Json, idx: U32) -> Json:
  match val:
    case JArr{items}:
      at.go(items, idx)
    case other:
      JNull{}

# what wf.go checks: a value, the cells of an array, or the cells of an object
type Shape is Data:
  WVal{}
  WArr{}
  WObj{}

# whether a value, or a chain of cells, has the shape the parser and the
# builders give: arrays and objects are chains of cells ending in JNil, no
# cell stands where a value belongs, and a number's text is a JSON number
def wf.go(val: Json, shape: Shape) -> Bool:
  match val shape:
    case JNull{} WVal{}:
      True{}
    case JBool{_} WVal{}:
      True{}
    case JNum{raw} WVal{}:
      num.ok(raw)
    case JStr{_} WVal{}:
      True{}
    case JSpan{_, _} WVal{}:
      True{}
    case JArr{items} WVal{}:
      wf.go(items, WArr{})
    case JObj{pairs} WVal{}:
      wf.go(pairs, WObj{})
    case JNil{} WArr{}:
      True{}
    case JCons{hd, tl} WArr{}:
      Lazy.stop(Bool, Bool.not(wf.go(hd, WVal{})), False{}, _u => wf.go(tl, WArr{}))
    case JNil{} WObj{}:
      True{}
    case JPair{_, vv, rr} WObj{}:
      Lazy.stop(Bool, Bool.not(wf.go(vv, WVal{})), False{}, _u => wf.go(rr, WObj{}))
    case JBind{_, _, vv, rr} WObj{}:
      Lazy.stop(Bool, Bool.not(wf.go(vv, WVal{})), False{}, _u => wf.go(rr, WObj{}))
    case _ _:
      False{}

# whether a value is well-formed: the shape every value from the builders and
# from parse has. print writes JSON text for exactly these
def wf(val: Json) -> Bool:
  wf.go(val, WVal{})

# whether a chain of pairs has the key, stopping at the first match
def has.go(cells: Json, +key: String) -> Bool:
  match cells:
    case JPair{k2, _, rr}:
      Lazy.stop(Bool, find.eq(k2, key), True{}, _u => has.go(rr, key))
    case JBind{src, nn, _, rr}:
      Lazy.stop(Bool, span.eq(src, nn, key), True{}, _u => has.go(rr, key))
    case _:
      False{}

# whether an object has the key; false when the value is not an object
def has(val: Json, key: String) -> Bool:
  match val:
    case JObj{pairs}:
      has.go(pairs, key)
    case _:
      False{}

# how many cells a chain of array or object cells holds, and `acc` more
def len.go(cells: Json, acc: Nat) -> Nat:
  match cells:
    case JCons{_, tl}:
      len.go(tl, 1n+acc)
    case JPair{_, _, rr}:
      len.go(rr, 1n+acc)
    case JBind{_, _, _, rr}:
      len.go(rr, 1n+acc)
    case _:
      acc

# how many elements an array, or members an object, has; 0 for anything else
def len(val: Json) -> U32:
  match val:
    case JArr{items}:
      U32.from_nat(len.go(items, 0n))
    case JObj{pairs}:
      U32.from_nat(len.go(pairs, 0n))
    case _:
      0

# the elements of a chain of array cells, reversed onto `acc`
def items.go(cells: Json, acc: List<&2, Json>) -> List<&2, Json>:
  match cells:
    case JCons{hd, tl}:
      items.go(tl, hd <> acc)
    case _:
      acc

# an array's elements, in order; [] for anything else
def items(val: Json) -> List<&2, Json>:
  match val:
    case JArr{cells}:
      List.reverse(&2, Json, items.go(cells, []))
    case _:
      []

# an element read, put on the ones before it; none when it or one of them did
# not read
def as_list.add(-A: Data, got: Maybe<&2, A>, acc: Maybe<&2, List<&2, A>>) -> Maybe<&2, List<&2, A>>:
  match got acc:
    case Some{x} Some{xs}:
      Some{x <> xs}
    case _ _:
      None{}

# the elements of a chain of array cells as `one` reads them, reversed onto `acc`
def as_list.go(
  ~A: Data,
  ~one: Json -> Maybe<&2, A>,
  cells: Json,
  acc: Maybe<&2, List<&2, A>>
) -> Maybe<&2, List<&2, A>>:
  match cells:
    case JCons{hd, tl}:
      as_list.go(~A, ~one, tl, as_list.add(A, one(hd), acc))
    case _:
      acc

# the elements read, in their own order
def as_list.turn(-A: Data, got: Maybe<&2, List<&2, A>>) -> Maybe<&2, List<&2, A>>:
  match got:
    case Some{xs}:
      Some{List.reverse(&2, A, xs)}
    case None{}:
      None{}

# an array's elements as `one` reads them, in order; none when the value is not
# an array, or when `one` reads an element as none
def as_list(~A: Data, ~one: Json -> Maybe<&2, A>, val: Json) -> Maybe<&2, List<&2, A>>:
  match val:
    case JArr{cells}:
      as_list.turn(A, as_list.go(~A, ~one, cells, Some{[]}))
    case _:
      None{}

# an object's member: its name and its value
def Member() -> Data:
  Sigma<&2, &2, String, _ => Json>

# the members of a chain of object cells, reversed onto `acc`
def members.go(cells: Json, acc: List<&2, Member()>) -> List<&2, Member()>:
  match cells:
    case JPair{key, val, rest}:
      members.go(rest, (key, val) <> acc)
    case JBind{src, +nn, val, rest}:
      members.go(rest, (span.text(src, nn), val) <> acc)
    case _:
      acc

# an object's members, in order; [] for anything else
def members(val: Json) -> List<&2, Member()>:
  match val:
    case JObj{pairs}:
      List.reverse(&2, Member(), members.go(pairs, []))
    case _:
      []

# a chain of object cells with `key` as `new`, after the ones reversed in
# `acc`: the first cell of that name with its value changed, or one more cell
# at the end
def set.go(cells: Json, +key: String, +new: Json, +acc: Json) -> Json:
  match cells:
    case JPair{+k2, +val, +rest}:
      Lazy.pick(Json, find.eq(k2, key), _u => reverse(acc, JPair{k2, new, rest}),
        _u => set.go(rest, key, new, JPair{k2, val, acc}))
    case JBind{+src, +nn, +val, +rest}:
      Lazy.pick(Json, span.eq(src, nn, key), _u => reverse(acc, JBind{src, nn, new, rest}),
        _u => set.go(rest, key, new, JBind{src, nn, val, acc}))
    case _:
      reverse(acc, JPair{key, new, JNil{}})

# an object with one member set: in its place, or as the last. A value that is
# not an object is left as it is. Of a repeated key the first is set, which is
# the one get reads.
def set(val: Json, key: String, new: Json) -> Json:
  match val:
    case JObj{pairs}:
      JObj{set.go(pairs, key, new, JNil{})}
    case other:
      other

# whether a value is an array
def is_arr(val: Json) -> Bool:
  match val:
    case JArr{_}:
      True{}
    case _:
      False{}

# whether a value is an object
def is_obj(val: Json) -> Bool:
  match val:
    case JObj{_}:
      True{}
    case _:
      False{}

# a string, or none when the value is not one
def as_str(val: Json) -> Maybe<&2, String>:
  match val:
    case JStr{s}:
      Some{s}
    case JSpan{src, +n}:
      Some{span.text(src, n)}
    case other:
      None{}

# a boolean, or none when the value is not one
def as_bool(val: Json) -> Maybe<&2, Bool>:
  match val:
    case JBool{b}:
      Some{b}
    case other:
      None{}

# a number's text, or none when the value is not a number
def as_num(val: Json) -> Maybe<&2, String>:
  match val:
    case JNum{raw}:
      Some{raw}
    case other:
      None{}

# a number as a U32, or none when it is not one or does not fit
def as_u32(val: Json) -> Maybe<&2, U32>:
  match val:
    case JNum{raw}:
      U32.read(raw)
    case other:
      None{}

# the largest finite F32
def f32.top() -> F32:
  3.4028235e38

# a read that stayed finite; none when it did not. A JSON number never spells
# infinity, so an infinite read is a number too large for F32
def f32.fit.go(xx: F32, finite: Bool) -> Maybe<&2, F32>:
  match finite:
    case True{}:
      Some{xx}
    case False{}:
      None{}

# a read that stayed finite, or none
def f32.fit(got: Maybe<&2, F32>) -> Maybe<&2, F32>:
  match got:
    case Some{+xx}:
      f32.fit.go(xx, F32.is_le(F32.abs(xx), f32.top()))
    case None{}:
      None{}

# a number as an F32, or none when it is not one or does not fit. Trusted,
# not proved: `F32.read` in Bend's base library reads a decimal spelling as
# documented, rounding to nearest; as_f32 forwards to it
# (laws/AsF32ReadsFiniteFloats.bend states the rest)
def as_f32(val: Json) -> Maybe<&2, F32>:
  match val:
    case JNum{raw}:
      f32.fit(F32.read(raw))
    case other:
      None{}
