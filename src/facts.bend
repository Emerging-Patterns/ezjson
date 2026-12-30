# src/facts: laws of arrays, object members and whole numbers with their
# proofs, for a proof outside this package to import. Those marked `LAW:` are
# guarantees, like the ones under laws/; the rest are their lemmas.
import Base
import ./lazy.bend as Lazy
import ./value.bend as V

# --- arrays ---

# a list's elements as array cells
def arr_cells(items: List<&2, V.Json>) -> V.Json:  # noqa: L001 only the proofs below read it
  match items:
    case Nil{}:
      V.JNil{}
    case hd <> tl:
      V.JCons{hd, arr_cells(tl)}

# arr.go's cells turned around follow the ones it was given
law arr_turned:
  for xs: List<&2, V.Json>
  for acc: V.Json
  {V.reverse(V.arr.go(xs, acc), V.JNil{}) == V.reverse(acc, arr_cells(xs)) : V.Json}

# by the list
def arr_turned(xs, acc):
  match xs:
    case Nil{}:
      {==}
    case hd <> tl:
      arr_turned(tl, V.JCons{hd, acc})

# reading a list's cells turns them around once more
law items_turned:
  for xs: List<&2, V.Json>
  for acc: List<&2, V.Json>
  {List.reverse.go(&2, V.Json, V.items.go(arr_cells(xs), acc), [])
    == List.reverse.go(&2, V.Json, acc, xs) : List<&2, V.Json>}

# by the list
def items_turned(xs, acc):
  match xs:
    case Nil{}:
      {==}
    case hd <> tl:
      items_turned(tl, hd <> acc)

# LAW: items of an array built from a list is that list
law items_arr:
  for +xs: List<&2, V.Json>
  {V.items(V.arr(xs)) == xs : List<&2, V.Json>}

# read off the cells
def items_arr(xs):
  %Equal.sym(V.Json, V.reverse(V.arr.go(xs, V.JNil{}), V.JNil{}), arr_cells(xs), arr_turned(xs, V.JNil{})) :
    {V.items(V.JArr{_}) == xs : List<&2, V.Json>}
  items_turned(xs, [])

# --- objects ---

# a comparison that has missed stays missed
law eq_missed:
  for +aa: String
  for +bb: String
  {V.find.eq.go(aa, bb, False{}) == False{} : Bool}

# by their first characters
def eq_missed(aa, bb):
  match aa bb:
    case SNil{} SNil{}:
      {==}
    case SNil{} SCon{_y, _ys}:
      {==}
    case SCon{_x, _xs} SNil{}:
      {==}
    case SCon{_x, _xs} SCon{_y, _ys}:
      {==}

# key_eq, one character on, with its comparison named
law key_eq_at:
  for same: Bool
  for +as: String
  for +bs: String
  for ih: {V.find.eq(as, bs) == String.eq(as, bs) : Bool}
  {V.find.eq.go(as, bs, same) == String.eq.go(as, bs, same) : Bool}

# by that comparison
def key_eq_at(same, as, bs, ih):
  match same:
    case False{}:
      eq_missed(as, bs)
    case True{}:
      ih

# LAW: a search compares keys as String.eq does
law key_eq:
  for +aa: String
  for +bb: String
  {V.find.eq(aa, bb) == String.eq(aa, bb) : Bool}

# by the two texts
def key_eq(aa, bb):
  match aa bb:
    case SNil{} SNil{}:
      {==}
    case SNil{} SCon{_y, _ys}:
      {==}
    case SCon{_x, _xs} SNil{}:
      {==}
    case SCon{Chr{+xx}, +as} SCon{Chr{+yy}, +bs}:
      key_eq_at(Cmp.is_eq(U32.cmp(xx, yy)), as, bs, key_eq(as, bs))

# get_pair, with its comparison named
law get_pair_at:
  for +rest: V.Json
  for +key: String
  for same: Bool
  for +val: V.Json
  {V.find.at(rest, key, same, val) == Bool.pick(V.Json, same, val, V.find(rest, key)) : V.Json}

# by the pairs left
def get_pair_at(rest, key, same, val):
  match rest same:
    case V.JNull{} True{}:
      {==}
    case V.JNull{} False{}:
      {==}
    case V.JBool{_} True{}:
      {==}
    case V.JBool{_} False{}:
      {==}
    case V.JNum{_} True{}:
      {==}
    case V.JNum{_} False{}:
      {==}
    case V.JStr{_} True{}:
      {==}
    case V.JStr{_} False{}:
      {==}
    case V.JArr{_} True{}:
      {==}
    case V.JArr{_} False{}:
      {==}
    case V.JObj{_} True{}:
      {==}
    case V.JObj{_} False{}:
      {==}
    case V.JNil{} True{}:
      {==}
    case V.JNil{} False{}:
      {==}
    case V.JCons{_, _} True{}:
      {==}
    case V.JCons{_, _} False{}:
      {==}
    case V.JPair{_, _, _} True{}:
      {==}
    case V.JPair{_, _, _} False{}:
      {==}
    case V.JSpan{_, _} True{}:
      {==}
    case V.JSpan{_, _} False{}:
      {==}
    case V.JBind{_, _, _, _} True{}:
      {==}
    case V.JBind{_, _, _, _} False{}:
      {==}

# LAW: get reads an object's first pair when it has the key, else the rest
law get_pair:
  for +name: String
  for +val: V.Json
  for +rest: V.Json
  for +key: String
  {V.get(V.JObj{V.JPair{name, val, rest}}, key)
    == Bool.pick(V.Json, String.eq(name, key), val, V.get(V.JObj{rest}, key)) : V.Json}

# the search compares as String.eq does
def get_pair(name, val, rest, key):
  %key_eq(name, key) : {V.find.at(rest, key, V.find.eq(name, key), val)
    == Bool.pick(V.Json, _, val, V.find(rest, key)) : V.Json}
  get_pair_at(rest, key, V.find.eq(name, key), val)

# an early exit answers what a choice does
law stop_picks:
  for same: Bool
  for +rest: Bool
  {Lazy.stop(Bool, same, True{}, _u => rest) == Bool.pick(Bool, same, True{}, rest) : Bool}

# by the choice
def stop_picks(same, rest):
  match same:
    case True{}:
      {==}
    case False{}:
      {==}

# LAW: has is true when the first pair has the key, else as of the rest
law has_pair:
  for +name: String
  for +val: V.Json
  for +rest: V.Json
  for +key: String
  {V.has(V.JObj{V.JPair{name, val, rest}}, key)
    == Bool.pick(Bool, String.eq(name, key), True{}, V.has(V.JObj{rest}, key)) : Bool}

# the search compares as String.eq does
def has_pair(name, val, rest, key):
  %key_eq(name, key) : {Lazy.stop(Bool, V.find.eq(name, key), True{}, _u => V.has.go(rest, key))
    == Bool.pick(Bool, _, True{}, V.has.go(rest, key)) : Bool}
  stop_picks(V.find.eq(name, key), V.has.go(rest, key))

# --- whole numbers ---

# one more on the right of a sum
law add_succ:
  for aa: Nat
  for +bb: Nat
  {Nat.add(aa, 1n+bb) == 1n+Nat.add(aa, bb) : Nat}

# by the first number
def add_succ(aa, bb):
  match aa:
    case 0n:
      {==}
    case 1n+ap:
      Equal.cong(Nat, Nat, xx => 1n+xx, Nat.add(ap, 1n+bb), 1n+Nat.add(ap, bb), add_succ(ap, bb))

# nothing on the right of a sum
law add_zero:
  for aa: Nat
  {Nat.add(aa, 0n) == aa : Nat}

# by the number
def add_zero(aa):
  match aa:
    case 0n:
      {==}
    case 1n+ap:
      Equal.cong(Nat, Nat, xx => 1n+xx, Nat.add(ap, 0n), ap, add_zero(ap))

# False is not True
law false_true:
  for hh: {False{} == True{} : Bool}
  Empty

# what False would be, True is
def false_true(hh):
  %hh : Bool.pick(Type, _, Empty, Unit)
  Unit{}

# nothing is below 0
law none_below:
  for aa: Nat
  for hh: {Nat.is_lt(aa, 0n) == True{} : Bool}
  Empty

# by the number
def none_below(aa, hh):
  match aa:
    case 0n:
      false_true(hh)
    case 1n+_:
      false_true(hh)

# below a limit, so below one that is one more
law less_up:
  for aa: Nat
  for bb: Nat
  for hh: {Nat.is_lt(aa, bb) == True{} : Bool}
  {Nat.is_lt(aa, 1n+bb) == True{} : Bool}

# by both numbers
def less_up(aa, bb, hh):
  match aa bb:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+ap 0n:
      Empty.absurd({Nat.is_lt(ap, 0n) == True{} : Bool}, none_below(1n+ap, hh))
    case 1n+ap 1n+bp:
      less_up(ap, bp, hh)

# at most a number that is below a limit, so below it as well
law less_then:
  for aa: Nat
  for bb: Nat
  for cc: Nat
  for h1: {Nat.is_lt(aa, 1n+bb) == True{} : Bool}
  for h2: {Nat.is_lt(bb, cc) == True{} : Bool}
  {Nat.is_lt(aa, cc) == True{} : Bool}

# by the three numbers
def less_then(aa, bb, cc, h1, h2):
  match aa bb cc:
    case 0n +bb 0n:
      Empty.absurd({Nat.is_lt(0n, 0n) == True{} : Bool}, none_below(bb, h2))
    case 0n _ 1n+_:
      {==}
    case 1n+ap 0n cc:
      Empty.absurd({Nat.is_lt(1n+ap, cc) == True{} : Bool}, none_below(ap, h1))
    case 1n+ap 1n+bp 0n:
      Empty.absurd({Nat.is_lt(1n+ap, 0n) == True{} : Bool}, none_below(1n+bp, h2))
    case 1n+ap 1n+bp 1n+cp:
      less_then(ap, bp, cp, h1, h2)

# below a limit when one more is
law less_down:
  for aa: Nat
  for bb: Nat
  for hh: {Nat.is_lt(1n+aa, bb) == True{} : Bool}
  {Nat.is_lt(aa, bb) == True{} : Bool}

# by both numbers
def less_down(aa, bb, hh):
  match aa bb:
    case aa 0n:
      Empty.absurd({Nat.is_lt(aa, 0n) == True{} : Bool}, none_below(1n+aa, hh))
    case 0n 1n+_:
      {==}
    case 1n+ap 1n+bp:
      less_down(ap, bp, hh)

# the second part of a sum that is below a limit is below it
law less_part:
  for aa: Nat
  for +bb: Nat
  for +cc: Nat
  for hh: {Nat.is_lt(Nat.add(aa, bb), cc) == True{} : Bool}
  {Nat.is_lt(bb, cc) == True{} : Bool}

# by the first part
def less_part(aa, bb, cc, hh):
  match aa:
    case 0n:
      hh
    case 1n+(+ap):
      less_part(ap, bb, cc, less_down(Nat.add(ap, bb), cc, hh))

# a division by ten counts its number down: `left` is what is still to come
# before the next ten, `tens` and `ones` what it has. What it leaves is a digit
law ones_small:
  for nn: Nat
  for left: Nat
  for tens: Nat
  for +ones: Nat
  for hh: {Nat.is_lt(Nat.add(left, ones), 10n) == True{} : Bool}
  {Nat.is_lt(Pair.snd(Nat, Nat, Nat.divmod.go(nn, left, tens, ones)), 10n) == True{} : Bool}

# by the count
def ones_small(nn, left, tens, ones, hh):
  match nn left:
    case 0n +left:
      less_part(left, ones, 10n, hh)
    case 1n+np 0n:
      ones_small(np, ones, 1n+tens, 0n, Equal.trans(Bool, Nat.is_lt(Nat.add(ones, 0n), 10n), Nat.is_lt(ones, 10n),
        True{}, Equal.cong(Nat, Bool, xx => Nat.is_lt(xx, 10n), Nat.add(ones, 0n), ones, add_zero(ones)), hh))
    case 1n+np 1n+(+lp):
      ones_small(np, lp, tens, 1n+ones, Equal.trans(Bool, Nat.is_lt(Nat.add(lp, 1n+ones), 10n),
        Nat.is_lt(1n+Nat.add(lp, ones), 10n), True{}, Equal.cong(Nat, Bool, xx => Nat.is_lt(xx, 10n),
        Nat.add(lp, 1n+ones), 1n+Nat.add(lp, ones), add_succ(lp, ones)), hh))

# below one more than itself
law less_next:
  for aa: Nat
  {Nat.is_lt(aa, 1n+aa) == True{} : Bool}

# by the number
def less_next(aa):
  match aa:
    case 0n:
      {==}
    case 1n+ap:
      less_next(ap)

# the tens it finds are at most those it had and one for each it counts
law tens_few:
  for nn: Nat
  for left: Nat
  for +tens: Nat
  for ones: Nat
  {Nat.is_lt(Pair.fst(Nat, Nat, Nat.divmod.go(nn, left, tens, ones)), 1n+Nat.add(nn, tens)) == True{} : Bool}

# by the count
def tens_few(nn, left, tens, ones):
  match nn left:
    case 0n _:
      less_next(tens)
    case 1n+(+np) 0n:
      +ones2 = ones
      %add_succ(np, tens) : {Nat.is_lt(Pair.fst(Nat, Nat, Nat.divmod.go(np, ones2, 1n+tens, 0n)), 1n+_)
        == True{} : Bool}
      tens_few(np, ones2, 1n+tens, 0n)
    case 1n+(+np) 1n+(+lp):
      +ones2 = ones
      less_up(Pair.fst(Nat, Nat, Nat.divmod.go(np, lp, tens, 1n+ones2)), 1n+Nat.add(np, tens),
        tens_few(np, lp, tens, 1n+ones2))

# so of a number that is not 0 they are fewer than it
law tens_fewer:
  for +less: Nat
  {Nat.is_lt(Pair.fst(Nat, Nat, Nat.divmod.go(less, 8n, 0n, 1n)), 1n+less) == True{} : Bool}

# none are had at the start
def tens_fewer(less):
  %add_zero(less) : {Nat.is_lt(Pair.fst(Nat, Nat, Nat.divmod.go(less, 8n, 0n, 1n)), 1n+_) == True{} : Bool}
  tens_few(less, 8n, 0n, 1n)

# of a number that is not 0 it leaves tens or ones
law something_left:
  for nn: Nat
  for left: Nat
  for +tens: Nat
  for +ones: Nat
  for hh: {Nat.is_eq(Nat.add(ones, tens), 0n) == False{} : Bool}
  {Nat.is_eq(Nat.add(Pair.snd(Nat, Nat, Nat.divmod.go(nn, left, tens, ones)),
    Pair.fst(Nat, Nat, Nat.divmod.go(nn, left, tens, ones))), 0n) == False{} : Bool}

# by the count
def something_left(nn, left, tens, ones, hh):
  match nn left:
    case 0n _:
      hh
    case 1n+np 0n:
      something_left(np, ones, 1n+tens, 0n, {==})
    case 1n+np 1n+lp:
      something_left(np, lp, tens, 1n+ones, {==})

# where a number's first digit is read: at its start, or after its minus
def start(minus: Bool) -> V.Num:  # noqa: L001 only the proofs below read it
  match minus:
    case False{}:
      V.NStart{}
    case True{}:
      V.NInt{}

# a digit after the first
law next_digit:
  for ones: Nat
  for hh: {Nat.is_lt(ones, 10n) == True{} : Bool}
  {V.num.ok.step(V.NDig{}, U32.from_nat(Nat.add(48n, ones))) == V.NDig{} : V.Num}

# each of the ten
def next_digit(ones, hh):
  match ones:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n:
      {==}
    case 10n+(+more):
      Empty.absurd({V.num.ok.step(V.NDig{}, U32.from_nat(Nat.add(58n, more))) == V.NDig{} : V.Num},
        none_below(more, hh))

# a first digit that is no 0, at a number's start or after its minus
law first_digit:
  for minus: Bool
  for less: Nat
  for hh: {Nat.is_lt(1n+less, 10n) == True{} : Bool}
  {V.num.ok.step(start(minus), U32.from_nat(Nat.add(49n, less))) == V.NDig{} : V.Num}

# each of the nine
def first_digit(minus, less, hh):
  match minus less:
    case False{} 0n:
      {==}
    case False{} 1n:
      {==}
    case False{} 2n:
      {==}
    case False{} 3n:
      {==}
    case False{} 4n:
      {==}
    case False{} 5n:
      {==}
    case False{} 6n:
      {==}
    case False{} 7n:
      {==}
    case False{} 8n:
      {==}
    case True{} 0n:
      {==}
    case True{} 1n:
      {==}
    case True{} 2n:
      {==}
    case True{} 3n:
      {==}
    case True{} 4n:
      {==}
    case True{} 5n:
      {==}
    case True{} 6n:
      {==}
    case True{} 7n:
      {==}
    case True{} 8n:
      {==}
    case +minus 9n+(+more):
      Empty.absurd({V.num.ok.step(start(minus), U32.from_nat(Nat.add(58n, more))) == V.NDig{} : V.Num},
        none_below(more, hh))

# shown, for the parts a number has, when it holds of a smaller number (`ih`)
law shown_parts:
  for +minus: Bool
  for +fuel: Nat
  for +rest: String
  for parts: Nat & Nat
  for ih: @+less: Nat -> @+rest: String -> @hh: {Nat.is_lt(less, fuel) == True{} : Bool}
    -> {V.num.ok.go(Nat.show.go(fuel, 1n+less, rest), start(minus)) == V.num.ok.go(rest, V.NDig{}) : Bool}
  for h1: {Nat.is_lt(Pair.fst(Nat, Nat, parts), 1n+fuel) == True{} : Bool}
  for h2: {Nat.is_lt(Pair.snd(Nat, Nat, parts), 10n) == True{} : Bool}
  for h3: {Nat.is_eq(Nat.add(Pair.snd(Nat, Nat, parts), Pair.fst(Nat, Nat, parts)), 0n) == False{} : Bool}
  {V.num.ok.go(Nat.show.fin(fuel, rest, Nat.show.put(parts)), start(minus)) == V.num.ok.go(rest, V.NDig{}) : Bool}

# the last digit follows those before it, or is the first
def shown_parts(minus, fuel, rest, parts, ih, h1, h2, h3):
  match parts:
    case (0n, 0n):
      Empty.absurd({V.num.ok.go(SCon{Chr{48}, rest}, start(minus)) == V.num.ok.go(rest, V.NDig{}) : Bool},
        false_true(Equal.sym(Bool, True{}, False{}, h3)))
    case (0n, 1n+(+less)):
      Equal.cong(V.Num, Bool, st => V.num.ok.go(rest, st), V.num.ok.step(start(minus),
        U32.from_nat(Nat.add(49n, less))), V.NDig{}, first_digit(minus, less, h2))
    case (1n+(+tens), +ones):
      Equal.trans(Bool, V.num.ok.go(Nat.show.go(fuel, 1n+tens, SCon{Chr{U32.from_nat(Nat.add(48n, ones))}, rest}),
        start(minus)), V.num.ok.go(SCon{Chr{U32.from_nat(Nat.add(48n, ones))}, rest}, V.NDig{}),
        V.num.ok.go(rest, V.NDig{}), ih(tens, SCon{Chr{U32.from_nat(Nat.add(48n, ones))}, rest}, h1),
        Equal.cong(V.Num, Bool, st => V.num.ok.go(rest, st), V.num.ok.step(V.NDig{},
          U32.from_nat(Nat.add(48n, ones))), V.NDig{}, next_digit(ones, h2)))

# after the digits of a number that is not 0, a JSON number is among its digits
law shown:
  for +minus: Bool
  for +fuel: Nat
  for +less: Nat
  for +rest: String
  for +hh: {Nat.is_lt(less, fuel) == True{} : Bool}
  {V.num.ok.go(Nat.show.go(fuel, 1n+less, rest), start(minus)) == V.num.ok.go(rest, V.NDig{}) : Bool}

# by how many digits there can be
def shown(minus, fuel, less, rest, hh):
  match fuel:
    case 0n:
      Empty.absurd({V.num.ok.go(rest, start(minus)) == V.num.ok.go(rest, V.NDig{}) : Bool}, none_below(less, hh))
    case 1n+(+fp):
      shown_parts(minus, fp, rest, Nat.divmod.go(less, 8n, 0n, 1n), ll => rr => h1 => shown(minus, fp, ll, rr, h1),
        less_then(Pair.fst(Nat, Nat, Nat.divmod.go(less, 8n, 0n, 1n)), less, 1n+fp,
          tens_fewer(less), hh),
        ones_small(less, 8n, 0n, 1n, {==}), something_left(less, 8n, 0n, 1n, {==}))

# the text of a whole number is a JSON number, with a minus before it or not
law whole_ok:
  for +minus: Bool
  for +nn: Nat
  {V.num.ok.go(Nat.show(nn), start(minus)) == True{} : Bool}

# 0 is one digit
def whole_ok(minus, nn):
  match minus nn:
    case True{} 0n:
      {==}
    case False{} 0n:
      {==}
    case +minus 1n+(+less):
      shown(minus, 2n+less, less, SNil{}, less_up(less, 1n+less, less_next(less)))

# LAW: num of a JSON number's text is that number
law num_keeps:
  for +txt: String
  for ok: {V.num.ok(txt) == True{} : Bool}
  {V.num(txt) == V.JNum{txt} : V.Json}

# by whether it is one
def num_keeps(txt, ok):
  Equal.cong(Bool, V.Json, xx => V.num.go(txt, xx), V.num.ok(txt), True{}, ok)

# LAW: num of a Nat's text is that number
law num_whole:
  for +nn: Nat
  {V.num(Nat.show(nn)) == V.JNum{Nat.show(nn)} : V.Json}

# its text is one
def num_whole(nn):
  num_keeps(Nat.show(nn), whole_ok(False{}, nn))

# LAW: num of a Nat's text after a minus is that number
law num_below:
  for +nn: Nat
  {V.num(SCon{'-', Nat.show(nn)}) == V.JNum{SCon{'-', Nat.show(nn)}} : V.Json}

# its text is one after the minus
def num_below(nn):
  num_keeps(SCon{'-', Nat.show(nn)}, whole_ok(True{}, nn))
