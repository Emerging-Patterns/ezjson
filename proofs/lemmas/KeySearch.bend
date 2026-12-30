# get's key search, read over owned keys
import Base
import ../../src/value.bend as V
import ../../laws/SpansReadAsOwned.bend as L1
import ../../laws/defs/CursorAndNumberRules.bend as D1
import ./ArrayLength.bend as M1
import ../../src/facts.bend as Facts

# laws/SpansReadAsOwned.bend: the readers do not see spans

# comparing a span key is comparing the key it covers
law span_find:
  for +src: String
  for +nn: U32
  for +key: String
  {V.span.eq(src, nn, key) == V.find.eq(V.span.str(src, nn, U32.is_zero(nn)), key) : Bool}

def span_find(src, nn, key):
  Equal.trans(Bool, V.span.eq(src, nn, key), String.eq(V.span.str(src, nn, U32.is_zero(nn)), key),
    V.find.eq(V.span.str(src, nn, U32.is_zero(nn)), key), M1.span_eq_go(src, U32.is_zero(nn), key, nn),
    Equal.sym(Bool, V.find.eq(V.span.str(src, nn, U32.is_zero(nn)), key), String.eq(V.span.str(src, nn,
      U32.is_zero(nn)),
      key), Facts.key_eq(V.span.str(src, nn, U32.is_zero(nn)), key)))

# the rest of a key search, owned
law find_at_own:
  for +rest: V.Json
  for +key: String
  for eq: Bool
  for +vv: V.Json
  {D1.own(V.find.at(rest, key, eq, vv)) == V.find.at(D1.own(rest), key, eq, D1.own(vv)) : V.Json}

def find_at_own(rest, key, eq, _vv):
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
          find_at_own(x3, key, V.find.eq(x1, key), x2)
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
          Equal.trans(V.Json, D1.own(V.find.at(x4, key, V.span.eq(x1, x2, key), x3)),
            V.find.at(D1.own(x4), key, V.span.eq(x1, x2, key), D1.own(x3)),
            V.find.at(D1.own(x4), key, V.find.eq(V.span.str(x1, x2, U32.is_zero(x2)), key), D1.own(x3)),
            find_at_own(x4, key, V.span.eq(x1, x2, key), x3),
            Equal.cong(Bool, V.Json, zz => V.find.at(D1.own(x4), key, zz, D1.own(x3)), V.span.eq(x1, x2, key),
              V.find.eq(V.span.str(x1, x2, U32.is_zero(x2)), key), span_find(x1, x2, key)))

# a key search, owned
law find_own:
  for +cells: V.Json
  for +key: String
  {D1.own(V.find(cells, key)) == V.find(D1.own(cells), key) : V.Json}

def find_own(cells, key):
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
      find_at_own(x3, key, V.find.eq(x1, key), x2)
    case V.JSpan{+x1, +x2}:
      {==}
    case V.JBind{+x1, +x2, +x3, +x4}:
      Equal.trans(V.Json, D1.own(V.find.at(x4, key, V.span.eq(x1, x2, key), x3)),
        V.find.at(D1.own(x4), key, V.span.eq(x1, x2, key), D1.own(x3)),
        V.find.at(D1.own(x4), key, V.find.eq(V.span.str(x1, x2, U32.is_zero(x2)), key), D1.own(x3)),
        find_at_own(x4, key, V.span.eq(x1, x2, key), x3),
        Equal.cong(Bool, V.Json, zz => V.find.at(D1.own(x4), key, zz, D1.own(x3)), V.span.eq(x1, x2, key),
          V.find.eq(V.span.str(x1, x2, U32.is_zero(x2)), key), span_find(x1, x2, key)))

def L1.get_same(val, key):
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
      find_own(x1, key)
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
