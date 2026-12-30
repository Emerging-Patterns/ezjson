# an object's members as the pairs `obj` takes, and their names
import Base
import ../../src/value.bend as V

# the members as `obj` takes them
def pairs(ms: List<&2, V.Member()>) -> List<&1, String & V.Json>:
  match ms:
    case Nil{}:
      []
    case (name, val) <> rest:
      (name, val) <> pairs(rest)

# the members' names, in order
def names(ms: List<&2, V.Member()>) -> List<&2, String>:
  match ms:
    case Nil{}:
      []
    case (name, _) <> rest:
      name <> names(rest)
