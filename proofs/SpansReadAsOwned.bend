# proofs of laws/SpansReadAsOwned.bend
import Base
import ../src/value.bend as V
import ../src/lazy.bend as Lazy
import ../main.bend as Ezjson
import ../laws/SpansReadAsOwned.bend as Laws
import ../laws/defs/CursorAndNumberRules.bend as D1
import ./lemmas/KeySearch.bend as M1
import ./lemmas/PlainPrint.bend as M2

# at.go's early exit, owned
law at_own.at:
  for zz: Bool
  for +hd: V.Json
  for +tl: V.Json
  for +idx: U32
  for ih: {D1.own(V.at.go(tl, U32.sub(idx, 1))) == V.at.go(D1.own(tl), U32.sub(idx, 1)) : V.Json}
  {D1.own(Lazy.stop(V.Json, zz, hd, _u => V.at.go(tl, U32.sub(idx, 1)))) ==
    Lazy.stop(V.Json, zz, D1.own(hd), _u => V.at.go(D1.own(tl), U32.sub(idx, 1))) : V.Json}

def at_own.at(zz, _hd, _tl, _idx, ih):
  match zz:
    case True{}:
      {==}
    case False{}:
      ih

# an index search, owned
law at_own:
  for +cells: V.Json
  for +idx: U32
  {D1.own(V.at.go(cells, idx)) == V.at.go(D1.own(cells), idx) : V.Json}

def at_own(cells, idx):
  match cells:
    case V.JNull{}:
      {==}
    case V.JBool{+x1}:
      {==}
    case V.JNum{+x1}:
      {==}
    case V.JStr{+x1}:
      {==}
    case V.JArr{+x1}:
      {==}
    case V.JObj{+x1}:
      {==}
    case V.JNil{}:
      {==}
    case V.JCons{+x1, +x2}:
      at_own.at(U32.is_zero(idx), x1, x2, idx, at_own(x2, U32.sub(idx, 1)))
    case V.JPair{+x1, +x2, +x3}:
      {==}
    case V.JSpan{+x1, +x2}:
      {==}
    case V.JBind{+x1, +x2, +x3, +x4}:
      {==}

def Laws.at_same(val, idx):
  match val:
    case V.JNull{}:
      {==}
    case V.JBool{+x1}:
      {==}
    case V.JNum{+x1}:
      {==}
    case V.JStr{+x1}:
      {==}
    case V.JArr{+x1}:
      at_own(x1, idx)
    case V.JObj{+x1}:
      {==}
    case V.JNil{}:
      {==}
    case V.JCons{+x1, +x2}:
      {==}
    case V.JPair{+x1, +x2, +x3}:
      {==}
    case V.JSpan{+x1, +x2}:
      {==}
    case V.JBind{+x1, +x2, +x3, +x4}:
      {==}

def Laws.as_str_same(val):
  match val:
    case V.JNull{}:
      {==}
    case V.JBool{+x1}:
      {==}
    case V.JNum{+x1}:
      {==}
    case V.JStr{+x1}:
      {==}
    case V.JArr{+x1}:
      {==}
    case V.JObj{+x1}:
      {==}
    case V.JNil{}:
      {==}
    case V.JCons{+x1, +x2}:
      {==}
    case V.JPair{+x1, +x2, +x3}:
      {==}
    case V.JSpan{+x1, +x2}:
      Equal.cong(String, Maybe<&2, String>, zz => Some{zz}, V.span.text(x1, x2), V.span.str(x1, x2, U32.is_zero(x2)),
        M2.span_text(x1, x2))
    case V.JBind{+x1, +x2, +x3, +x4}:
      {==}

def Laws.as_bool_same(val):
  match val:
    case V.JNull{}:
      {==}
    case V.JBool{+x1}:
      {==}
    case V.JNum{+x1}:
      {==}
    case V.JStr{+x1}:
      {==}
    case V.JArr{+x1}:
      {==}
    case V.JObj{+x1}:
      {==}
    case V.JNil{}:
      {==}
    case V.JCons{+x1, +x2}:
      {==}
    case V.JPair{+x1, +x2, +x3}:
      {==}
    case V.JSpan{+x1, +x2}:
      {==}
    case V.JBind{+x1, +x2, +x3, +x4}:
      {==}

def Laws.as_num_same(val):
  match val:
    case V.JNull{}:
      {==}
    case V.JBool{+x1}:
      {==}
    case V.JNum{+x1}:
      {==}
    case V.JStr{+x1}:
      {==}
    case V.JArr{+x1}:
      {==}
    case V.JObj{+x1}:
      {==}
    case V.JNil{}:
      {==}
    case V.JCons{+x1, +x2}:
      {==}
    case V.JPair{+x1, +x2, +x3}:
      {==}
    case V.JSpan{+x1, +x2}:
      {==}
    case V.JBind{+x1, +x2, +x3, +x4}:
      {==}

def Laws.as_u32_same(val):
  match val:
    case V.JNull{}:
      {==}
    case V.JBool{+x1}:
      {==}
    case V.JNum{+x1}:
      {==}
    case V.JStr{+x1}:
      {==}
    case V.JArr{+x1}:
      {==}
    case V.JObj{+x1}:
      {==}
    case V.JNil{}:
      {==}
    case V.JCons{+x1, +x2}:
      {==}
    case V.JPair{+x1, +x2, +x3}:
      {==}
    case V.JSpan{+x1, +x2}:
      {==}
    case V.JBind{+x1, +x2, +x3, +x4}:
      {==}

def Laws.as_f32_same(val):
  match val:
    case V.JNull{}:
      {==}
    case V.JBool{+x1}:
      {==}
    case V.JNum{+x1}:
      {==}
    case V.JStr{+x1}:
      {==}
    case V.JArr{+x1}:
      {==}
    case V.JObj{+x1}:
      {==}
    case V.JNil{}:
      {==}
    case V.JCons{+x1, +x2}:
      {==}
    case V.JPair{+x1, +x2, +x3}:
      {==}
    case V.JSpan{+x1, +x2}:
      {==}
    case V.JBind{+x1, +x2, +x3, +x4}:
      {==}

# the rest of a lookup, owned
law lookup_at_own:
  for +rest: V.Json
  for +key: String
  for eq: Bool
  for +vv: V.Json
  {D1.own_m(V.lookup.at(rest, key, eq, vv)) == V.lookup.at(D1.own(rest), key, eq, D1.own(vv)) : Maybe<&2, V.Json>}

def lookup_at_own(rest, key, eq, _vv):
  match rest:
    case V.JNull{}:
      match eq:
        case True{}:
          {==}
        case False{}:
          {==}
    case V.JBool{+x1}:
      match eq:
        case True{}:
          {==}
        case False{}:
          {==}
    case V.JNum{+x1}:
      match eq:
        case True{}:
          {==}
        case False{}:
          {==}
    case V.JStr{+x1}:
      match eq:
        case True{}:
          {==}
        case False{}:
          {==}
    case V.JArr{+x1}:
      match eq:
        case True{}:
          {==}
        case False{}:
          {==}
    case V.JObj{+x1}:
      match eq:
        case True{}:
          {==}
        case False{}:
          {==}
    case V.JNil{}:
      match eq:
        case True{}:
          {==}
        case False{}:
          {==}
    case V.JCons{+x1, +x2}:
      match eq:
        case True{}:
          {==}
        case False{}:
          {==}
    case V.JPair{+x1, +x2, +x3}:
      match eq:
        case True{}:
          {==}
        case False{}:
          lookup_at_own(x3, key, V.find.eq(x1, key), x2)
    case V.JSpan{+x1, +x2}:
      match eq:
        case True{}:
          {==}
        case False{}:
          {==}
    case V.JBind{+x1, +x2, +x3, +x4}:
      match eq:
        case True{}:
          {==}
        case False{}:
          Equal.trans(Maybe<&2, V.Json>, D1.own_m(V.lookup.at(x4, key, V.span.eq(x1, x2, key), x3)),
            V.lookup.at(D1.own(x4), key, V.span.eq(x1, x2, key), D1.own(x3)),
            V.lookup.at(D1.own(x4), key, V.find.eq(V.span.str(x1, x2, U32.is_zero(x2)), key), D1.own(x3)),
            lookup_at_own(x4, key, V.span.eq(x1, x2, key), x3),
            Equal.cong(Bool, Maybe<&2, V.Json>, zz => V.lookup.at(D1.own(x4), key, zz, D1.own(x3)),
  V.span.eq(x1, x2, key),
              V.find.eq(V.span.str(x1, x2, U32.is_zero(x2)), key), M1.span_find(x1, x2, key)))

# a lookup, owned
law lookup_own:
  for +cells: V.Json
  for +key: String
  {D1.own_m(V.lookup.go(cells, key)) == V.lookup.go(D1.own(cells), key) : Maybe<&2, V.Json>}

def lookup_own(cells, key):
  match cells:
    case V.JNull{}:
      {==}
    case V.JBool{+x1}:
      {==}
    case V.JNum{+x1}:
      {==}
    case V.JStr{+x1}:
      {==}
    case V.JArr{+x1}:
      {==}
    case V.JObj{+x1}:
      {==}
    case V.JNil{}:
      {==}
    case V.JCons{+x1, +x2}:
      {==}
    case V.JPair{+x1, +x2, +x3}:
      lookup_at_own(x3, key, V.find.eq(x1, key), x2)
    case V.JSpan{+x1, +x2}:
      {==}
    case V.JBind{+x1, +x2, +x3, +x4}:
      Equal.trans(Maybe<&2, V.Json>, D1.own_m(V.lookup.at(x4, key, V.span.eq(x1, x2, key), x3)),
        V.lookup.at(D1.own(x4), key, V.span.eq(x1, x2, key), D1.own(x3)),
        V.lookup.at(D1.own(x4), key, V.find.eq(V.span.str(x1, x2, U32.is_zero(x2)), key), D1.own(x3)),
        lookup_at_own(x4, key, V.span.eq(x1, x2, key), x3),
        Equal.cong(Bool, Maybe<&2, V.Json>, zz => V.lookup.at(D1.own(x4), key, zz, D1.own(x3)), V.span.eq(x1, x2, key),
          V.find.eq(V.span.str(x1, x2, U32.is_zero(x2)), key), M1.span_find(x1, x2, key)))

def Laws.lookup_same(val, key):
  match val:
    case V.JObj{+x1}:
      lookup_own(x1, key)
    case V.JNull{}:
      {==}
    case V.JBool{+x1}:
      {==}
    case V.JNum{+x1}:
      {==}
    case V.JStr{+x1}:
      {==}
    case V.JArr{+x1}:
      {==}
    case V.JNil{}:
      {==}
    case V.JCons{+x1, +x2}:
      {==}
    case V.JPair{+x1, +x2, +x3}:
      {==}
    case V.JSpan{+x1, +x2}:
      {==}
    case V.JBind{+x1, +x2, +x3, +x4}:
      {==}

# the default over an owned answer is the owned default
law default_own:
  for got: Maybe<&2, V.Json>
  for +other: V.Json
  {D1.own(Maybe.default(&2, V.Json, got, other)) == Maybe.default(&2, V.Json, D1.own_m(got), D1.own(other)) : V.Json}

def default_own(got, other):
  match got:
    case Some{x}:
      {==}
    case None{}:
      {==}

def Laws.get_or_same(val, key, other):
  Equal.trans(V.Json, D1.own(Ezjson.get_or(val, key, other)),
    Maybe.default(&2, V.Json, D1.own_m(V.lookup(val, key)), D1.own(other)),
    Ezjson.get_or(D1.own(val), key, D1.own(other)),
    default_own(V.lookup(val, key), other),
    Equal.cong(Maybe<&2, V.Json>, V.Json, zz => Maybe.default(&2, V.Json, zz, D1.own(other)),
      D1.own_m(V.lookup(val, key)), V.lookup(D1.own(val), key), Laws.lookup_same(val, key)))
