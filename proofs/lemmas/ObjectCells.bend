# an object's members listed, and one of them set, by plain recursion, which is
# what the proofs read; and that src/value.bend's loops give the same
import Base
import ../../src/value.bend as V
import ../../src/lazy.bend as Lazy

# the members of a chain of object cells, in order
def cells_members(cells: V.Json) -> List<&2, V.Member()>:
  match cells:
    case V.JPair{key, val, rest}:
      (key, val) <> cells_members(rest)
    case V.JBind{src, +nn, val, rest}:
      (V.span.text(src, nn), val) <> cells_members(rest)
    case _:
      []

# a chain of object cells with `key` as `new`
def cells_set(cells: V.Json, +key: String, +new: V.Json) -> V.Json:
  match cells:
    case V.JPair{+k2, +val, +rest}:
      Lazy.pick(V.Json, V.find.eq(k2, key), _u => V.JPair{k2, new, rest},
        _u => V.JPair{k2, val, cells_set(rest, key, new)})
    case V.JBind{+src, +nn, +val, +rest}:
      Lazy.pick(V.Json, V.span.eq(src, nn, key), _u => V.JBind{src, nn, new, rest},
        _u => V.JBind{src, nn, val, cells_set(rest, key, new)})
    case _:
      V.JPair{key, new, V.JNil{}}

# members.go's members turned around follow the ones it was given
law members_turned:
  for cells: V.Json
  for acc: List<&2, V.Member()>
  {List.reverse.go(&2, V.Member(), V.members.go(cells, acc), []) ==
    List.reverse.go(&2, V.Member(), acc, cells_members(cells)) : List<&2, V.Member()>}

def members_turned(cells, acc):
  match cells:
    case V.JNull{}:
      {==}
    case V.JBool{_}:
      {==}
    case V.JNum{_}:
      {==}
    case V.JStr{_}:
      {==}
    case V.JArr{_}:
      {==}
    case V.JObj{_}:
      {==}
    case V.JNil{}:
      {==}
    case V.JCons{_, _}:
      {==}
    case V.JPair{key, val, rest}:
      members_turned(rest, (key, val) <> acc)
    case V.JSpan{_, _}:
      {==}
    case V.JBind{src, +nn, val, rest}:
      members_turned(rest, (V.span.text(src, nn), val) <> acc)

# members reads the plain members
law members_plain:
  for cells: V.Json
  {V.members(V.JObj{cells}) == cells_members(cells) : List<&2, V.Member()>}

def members_plain(cells):
  members_turned(cells, [])

# cells put back in front of a choice are the choice of either with them put back
law pick_back:
  for hit: Bool
  for -acc: V.Json
  for -yes: V.Json
  for -no: V.Json
  for -went: V.Json
  for ih: {went == V.reverse(acc, no) : V.Json}
  {Lazy.pick(V.Json, hit, _u => V.reverse(acc, yes), _u => went) ==
    V.reverse(acc, Lazy.pick(V.Json, hit, _u => yes, _u => no)) : V.Json}

def pick_back(hit, _acc, _yes, _no, _went, ih):
  match hit:
    case True{}:
      {==}
    case False{}:
      ih

# set.go's cells follow the ones it was given
law set_turned:
  for +cells: V.Json
  for +key: String
  for +new: V.Json
  for +acc: V.Json
  {V.set.go(cells, key, new, acc) == V.reverse(acc, cells_set(cells, key, new)) : V.Json}

def set_turned(cells, key, new, acc):
  match cells:
    case V.JNull{}:
      {==}
    case V.JBool{_}:
      {==}
    case V.JNum{_}:
      {==}
    case V.JStr{_}:
      {==}
    case V.JArr{_}:
      {==}
    case V.JObj{_}:
      {==}
    case V.JNil{}:
      {==}
    case V.JCons{_, _}:
      {==}
    case V.JPair{+k2, +val, +rest}:
      pick_back(V.find.eq(k2, key), acc, V.JPair{k2, new, rest}, V.JPair{k2, val, cells_set(rest, key, new)},
        V.set.go(rest, key, new, V.JPair{k2, val, acc}), set_turned(rest, key, new, V.JPair{k2, val, acc}))
    case V.JSpan{_, _}:
      {==}
    case V.JBind{+src, +nn, +val, +rest}:
      pick_back(V.span.eq(src, nn, key), acc, V.JBind{src, nn, new, rest},
        V.JBind{src, nn, val, cells_set(rest, key, new)}, V.set.go(rest, key, new, V.JBind{src, nn, val, acc}),
        set_turned(rest, key, new, V.JBind{src, nn, val, acc}))

# set changes the plain cells
law set_plain:
  for +cells: V.Json
  for +key: String
  for +new: V.Json
  {V.set(V.JObj{cells}, key, new) == V.JObj{cells_set(cells, key, new)} : V.Json}

def set_plain(cells, key, new):
  Equal.cong(V.Json, V.Json, zz => V.JObj{zz}, V.set.go(cells, key, new, V.JNil{}), cells_set(cells, key, new),
    set_turned(cells, key, new, V.JNil{}))
