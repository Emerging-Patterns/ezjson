# proofs of laws/NumBuildsOrNull.bend
import Base
import ../src/facts.bend as Facts
import ../src/value.bend as V
import ../laws/NumBuildsOrNull.bend as Laws

def Laws.num_keeps(txt, h_ok):
  Facts.num_keeps(txt, h_ok)

def Laws.num_null(txt, h_bad):
  bad = Equal.sym(Bool, V.num.ok(txt), False{}, h_bad)
  %bad : {V.num.go(txt, _) == V.JNull{} : V.Json}
  {==}
