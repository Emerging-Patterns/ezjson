# proofs of laws/MembersGivesPairs.bend
import Base
import ../src/value.bend as V
import ../main.bend as Ezjson
import ../laws/MembersGivesPairs.bend as Laws
import ../laws/defs/CursorAndNumberRules.bend as D2
import ../laws/defs/Members.bend as D3
import ../laws/defs/ObjectTest.bend as D1
import ./lemmas/ArrayLength.bend as M1
import ./lemmas/LexemeOrder.bend as M2
import ./lemmas/ObjectCells.bend as M3
import ./lemmas/PlainCells.bend as M4
import ./lemmas/PlainPrint.bend as M5

# the plain members read back the plain cells
law members_cells:
  for +ms: List<&2, V.Member()>
  {M3.cells_members(M4.obj_cells(D3.pairs(ms))) == ms : List<&2, V.Member()>}

def members_cells(ms):
  match ms:
    case Nil{}:
      {==}
    case (+name, +val) <> +rest:
      Equal.cong(List<&2, V.Member()>, List<&2, V.Member()>, zz => (name, val) <> zz,
        M3.cells_members(M4.obj_cells(D3.pairs(rest))), rest, members_cells(rest))

def Laws.members_obj(ms):
  Equal.trans(List<&2, V.Member()>, V.members(V.obj(D3.pairs(ms))), V.members(V.JObj{M4.obj_cells(D3.pairs(ms))}), ms,
    Equal.cong(V.Json, List<&2, V.Member()>, zz => V.members(zz), V.obj(D3.pairs(ms)),
      V.JObj{M4.obj_cells(D3.pairs(ms))}, M4.obj_plain(D3.pairs(ms))),
    Equal.trans(List<&2, V.Member()>, V.members(V.JObj{M4.obj_cells(D3.pairs(ms))}),
      M3.cells_members(M4.obj_cells(D3.pairs(ms))), ms, M3.members_plain(M4.obj_cells(D3.pairs(ms))),
      members_cells(ms)))

# what cells_back says of a chain
def back_goal(cells: V.Json) -> Type:
  {D2.own(M4.obj_cells(D3.pairs(M3.cells_members(cells)))) == D2.own(cells) : V.Json}

# the cells of a chain's members are `same` as the chain
law cells_back:
  for +cells: V.Json
  for +h_wf: {V.wf.go(cells, V.WObj{}) == True{} : Bool}
  back_goal(cells)

def cells_back(cells, h_wf):
  match cells:
    case V.JNull{}:
      Empty.absurd(back_goal(V.JNull{}), M2.false_true(h_wf))
    case V.JBool{b0}:
      Empty.absurd(back_goal(V.JBool{b0}), M2.false_true(h_wf))
    case V.JNum{r0}:
      Empty.absurd(back_goal(V.JNum{r0}), M2.false_true(h_wf))
    case V.JStr{s0}:
      Empty.absurd(back_goal(V.JStr{s0}), M2.false_true(h_wf))
    case V.JArr{c0}:
      Empty.absurd(back_goal(V.JArr{c0}), M2.false_true(h_wf))
    case V.JObj{p0}:
      Empty.absurd(back_goal(V.JObj{p0}), M2.false_true(h_wf))
    case V.JNil{}:
      {==}
    case V.JCons{h0, t0}:
      Empty.absurd(back_goal(V.JCons{h0, t0}), M2.false_true(h_wf))
    case V.JPair{+key, +val, +rest}:
      Equal.cong(V.Json, V.Json, zz => V.JPair{key, D2.own(val), zz},
        D2.own(M4.obj_cells(D3.pairs(M3.cells_members(rest)))), D2.own(rest),
        cells_back(rest, M2.stop_r(V.wf.go(val, V.WVal{}), V.wf.go(rest, V.WObj{}), h_wf)))
    case V.JSpan{s0, n0}:
      Empty.absurd(back_goal(V.JSpan{s0, n0}), M2.false_true(h_wf))
    case V.JBind{+src, +nn, +val, +rest}:
      Equal.trans(V.Json,
        V.JPair{V.span.text(src, nn), D2.own(val), D2.own(M4.obj_cells(D3.pairs(M3.cells_members(rest))))},
        V.JPair{V.span.text(src, nn), D2.own(val), D2.own(rest)},
        V.JPair{V.span.str(src, nn, U32.is_zero(nn)), D2.own(val), D2.own(rest)},
        Equal.cong(V.Json, V.Json, zz => V.JPair{V.span.text(src, nn), D2.own(val), zz},
          D2.own(M4.obj_cells(D3.pairs(M3.cells_members(rest)))), D2.own(rest),
          cells_back(rest, M2.stop_r(V.wf.go(val, V.WVal{}), V.wf.go(rest, V.WObj{}), h_wf))),
        Equal.cong(String, V.Json, zz => V.JPair{zz, D2.own(val), D2.own(rest)}, V.span.text(src, nn),
          V.span.str(src, nn, U32.is_zero(nn)), M5.span_text(src, nn)))

# the object of an object's members, over its plain cells
law object_back:
  for +cells: V.Json
  for +h_wf: {V.wf.go(cells, V.WObj{}) == True{} : Bool}
  {D2.own(V.obj(D3.pairs(V.members(V.JObj{cells})))) == D2.own(V.JObj{cells}) : V.Json}

def object_back(cells, h_wf):
  ms = Equal.sym(List<&2, V.Member()>, V.members(V.JObj{cells}), M3.cells_members(cells), M3.members_plain(cells))
  %ms : {D2.own(V.obj(D3.pairs(_))) == D2.own(V.JObj{cells}) : V.Json}
  ob = Equal.sym(V.Json, V.obj(D3.pairs(M3.cells_members(cells))),
    V.JObj{M4.obj_cells(D3.pairs(M3.cells_members(cells)))}, M4.obj_plain(D3.pairs(M3.cells_members(cells))))
  %ob : {D2.own(_) == D2.own(V.JObj{cells}) : V.Json}
  Equal.cong(V.Json, V.Json, zz => V.JObj{zz}, D2.own(M4.obj_cells(D3.pairs(M3.cells_members(cells)))),
    D2.own(cells), cells_back(cells, h_wf))

# what members_back says of a value
def object_goal(val: V.Json) -> Type:
  {D2.own(Ezjson.obj(D3.pairs(Ezjson.members(val)))) == D2.own(val) : V.Json}

def Laws.members_back(val, h_wf, h_obj):
  match val:
    case V.JNull{}:
      Empty.absurd(object_goal(V.JNull{}), M2.false_true(h_obj))
    case V.JBool{b0}:
      Empty.absurd(object_goal(V.JBool{b0}), M2.false_true(h_obj))
    case V.JNum{r0}:
      Empty.absurd(object_goal(V.JNum{r0}), M2.false_true(h_obj))
    case V.JStr{s0}:
      Empty.absurd(object_goal(V.JStr{s0}), M2.false_true(h_obj))
    case V.JArr{c0}:
      Empty.absurd(object_goal(V.JArr{c0}), M2.false_true(h_obj))
    case V.JObj{+cells}:
      object_back(cells, h_wf)
    case V.JNil{}:
      Empty.absurd(object_goal(V.JNil{}), M2.false_true(h_obj))
    case V.JCons{h0, t0}:
      Empty.absurd(object_goal(V.JCons{h0, t0}), M2.false_true(h_obj))
    case V.JPair{k0, v0, r0}:
      Empty.absurd(object_goal(V.JPair{k0, v0, r0}), M2.false_true(h_obj))
    case V.JSpan{s0, n0}:
      Empty.absurd(object_goal(V.JSpan{s0, n0}), M2.false_true(h_obj))
    case V.JBind{s0, n0, v0, r0}:
      Empty.absurd(object_goal(V.JBind{s0, n0, v0, r0}), M2.false_true(h_obj))

def Laws.members_not_obj(val, h_kind):
  match val:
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
    case V.JObj{p0}:
      Empty.absurd({Ezjson.members(V.JObj{p0}) == [] : List<&2, V.Member()>}, M1.true_false(h_kind))
    case V.JNil{}:
      {==}
    case V.JCons{_, _}:
      {==}
    case V.JPair{_, _, _}:
      {==}
    case V.JSpan{_, _}:
      {==}
    case V.JBind{_, _, _, _}:
      {==}
