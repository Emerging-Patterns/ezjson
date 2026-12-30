# arrays of words as data, which a proof may use more than once, and the
# octets read from them
import Base
import ../../octets.bend as Octets
import ../words.bend as Words

# an array of words
type Tree is Data:  # noqa: L001 only the lemmas read it
  Leaf{word: U32}
  Node{xs: Tree, ys: Tree}

# the array it says
def held(tree: Tree) -> Array<U32>:  # noqa: L001 only the lemmas read it
  match tree:
    case Leaf{word}:
      ALeaf{word}
    case Node{xs, ys}:
      ANode{held(xs), held(ys)}

# what was read
def got(pair: Array<U32> & U32) -> U32:  # noqa: L001 only the lemmas read it
  (_, word) = pair
  word

# that some data says this array
def Held(words: Array<U32>) -> Type:  # noqa: L001 only the lemmas read it
  &tree: Tree -> {held(tree) == words : Array<U32>}

# two halves that some data says
def is_held.node(-xs: Array<U32>, -ys: Array<U32>, hx: Held(xs), hy: Held(ys)) -> Held(ANode{xs, ys}):
  (tx, ex) = hx
  (ty, ey) = hy
  %ex : Held(ANode{_, ys})
  %ey : Held(ANode{held(tx), _})
  (Node{tx, ty}, {==})

# some data says every array
law is_held:
  for words: Array<U32>
  Held(words)

# by the array
def is_held(words):
  match words:
    case ALeaf{+word}:
      (Leaf{word}, {==})
    case ANode{xs, ys}:
      is_held.node(xs, ys, is_held(xs), is_held(ys))

# reading from an array leaves it as it is, from a node of it
law get_same.go:
  for +tree: Tree
  for +size: U32
  for +at: U32
  for low: Bool
  {(held(tree), got(Array.get.go(U32, held(tree), size, at, low))) == Array.get.go(U32, held(tree), size, at, low) :
    Array<U32> & U32}

def get_same.go(tree, size, at, low):
  match tree low:
    case Leaf{_} _:
      {==}
    case Node{+xs, +ys} True{}:
      %get_same.go(xs, U32.shr(size), at, U32.is_lt(at, U32.shr(U32.shr(size)))) :
        {(ANode{held(xs), held(ys)}, got(Array.swap.lo(U32, held(ys), _))) == Array.swap.lo(U32, held(ys), _) :
          Array<U32> & U32}
      {==}
    case Node{+xs, +ys} False{}:
      %get_same.go(ys, U32.shr(size), U32.sub(at, U32.shr(size)),
        U32.is_lt(U32.sub(at, U32.shr(size)), U32.shr(U32.shr(size)))) :
        {(ANode{held(xs), held(ys)}, got(Array.swap.hi(U32, held(xs), _))) == Array.swap.hi(U32, held(xs), _) :
          Array<U32> & U32}
      {==}

# so does counting its words
law size_same:
  for +tree: Tree
  {(held(tree), got(Array.size(U32, held(tree)))) == Array.size(U32, held(tree)) : Array<U32> & U32}

# by the tree
def size_same(tree):
  match tree:
    case Leaf{_}:
      {==}
    case Node{+xs, +ys}:
      %size_same(xs) :
        {(ANode{held(xs), held(ys)}, got(Array.size.node(U32, held(ys), _))) == Array.size.node(U32, held(ys), _) :
          Array<U32> & U32}
      {==}

# reading from an array leaves it as it is
law get_same:
  for +tree: Tree
  for +at: U32
  {(held(tree), got(Array.get(U32, held(tree), at))) == Array.get(U32, held(tree), at) : Array<U32> & U32}

# by the place its size gives
def get_same(tree, at):
  %size_same(tree) :
    {(held(tree), got(Array.get.at(U32, at, _))) == Array.get.at(U32, at, _) : Array<U32> & U32}
  +size = got(Array.size(U32, held(tree)))
  +low = U32.and(at, U32.sub(size, 1))
  get_same.go(tree, size, low, U32.is_lt(low, U32.shr(size)))

# the octet at a place
def octet(tree: Tree, +at: U32) -> U32:  # noqa: L001 only the lemmas read it
  got(Octets.peek(held(tree), at))

# reading an octet leaves the array as it is
law peek_same:
  for +tree: Tree
  for +at: U32
  {(held(tree), octet(tree, at)) == Octets.peek(held(tree), at) : Array<U32> & U32}

# by the word read
def peek_same(tree, at):
  %get_same(tree, U32.shrn(at, 2n)) :
    {(held(tree), got(Octets.peek.of(Octets.shift(at), _))) == Octets.peek.of(Octets.shift(at), _) :
      Array<U32> & U32}
  {==}

# the octets from a place on
def octets(+tree: Tree, left: Nat, +at: U32) -> List<&2, U32>:  # noqa: L001 only the lemmas read it
  match left:
    case 0n:
      []
    case 1n+left:
      octet(tree, at) <> octets(tree, left, U32.add(at, 1))

law octets_same.go:
  for +tree: Tree
  for left: Nat
  for +at: U32
  {octets(tree, left, at) == Octets.octets.go(left, (held(tree), octet(tree, at)), at) : List<&2, U32>}

def octets_same.go(tree, left, at):
  match left:
    case 0n:
      {==}
    case 1n+left:
      %peek_same(tree, U32.add(at, 1)) :
        {octet(tree, at) <> octets(tree, left, U32.add(at, 1)) ==
          octet(tree, at) <> Octets.octets.go(left, _, U32.add(at, 1)) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, xs => octet(tree, at) <> xs, octets(tree, left, U32.add(at, 1)),
        Octets.octets.go(left, (held(tree), octet(tree, U32.add(at, 1))), U32.add(at, 1)),
        octets_same.go(tree, left, U32.add(at, 1)))

# are what the reader's octets are
law octets_same:
  for +tree: Tree
  for +len: U32
  {octets(tree, U32.to_nat(len), 0) == Octets.octets(len, held(tree)) : List<&2, U32>}

# from the first place
def octets_same(tree, len):
  %peek_same(tree, 0) : {octets(tree, U32.to_nat(len), 0) == Octets.octets.go(U32.to_nat(len), _, 0) : List<&2, U32>}
  octets_same.go(tree, U32.to_nat(len), 0)

# the `count` octets before a place as characters, the last first
def back(+tree: Tree, count: Nat, +at: U32) -> List<&2, Char>:  # noqa: L001 only the lemmas read it
  match count:
    case 0n:
      []
    case 1n+count:
      Chr{octet(tree, U32.sub(at, 1))} <> back(tree, count, U32.sub(at, 1))

# one more, once the place is past it
law back_more:
  for +tree: Tree
  for +count: Nat
  for +at: U32
  {Chr{octet(tree, at)} <> back(tree, count, at) == back(tree, 1n+count, U32.add(at, 1)) : List<&2, Char>}

# by the place one more being past it
def back_more(tree, count, at):
  %Words.u32_dec_inc(at) :
    {Chr{octet(tree, _)} <> back(tree, count, _) ==
      Chr{octet(tree, U32.sub(U32.add(at, 1), 1))} <> back(tree, count, U32.sub(U32.add(at, 1), 1)) : List<&2, Char>}
  {==}
