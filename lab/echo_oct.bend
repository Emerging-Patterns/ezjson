import Base
import ../ezjson/main.bend as Json
import ../ezjson/src/value.bend as V
import ../ezjson/src/utf8.bend as Utf8
import ../ezjson/src/octets.bend as Octets

# per line of octets in decimal: the characters they are, what parse_octets
# says and what parse says of the characters
def said(m: Maybe<&2, V.Json>) -> String:
  match m:
    case None{}: "-"
    case Some{v}: Json.print(v)

def num(m: Maybe<&2, U32>) -> U32:
  match m:
    case None{}: 0
    case Some{n}: n

def nums(xs: List<&2, String>) -> List<&2, U32>:
  match xs:
    case Nil{}: []
    case Con{x, t}: num(U32.read(x)) <> nums(t)

def put(got: Array<U32> & U32, +i: U32, v: U32, sh: Nat) -> Array<U32>:
  (a, w) = got
  Array.set(U32, a, i, U32.or(w, U32.shln(v, sh)))

# all ones first, so that what is past the end is no zero
def clear(got: Array<U32> & U32, +i: U32, sh: Nat) -> Array<U32>:
  (a, w) = got
  Array.set(U32, a, i, U32.and(w, U32.xor(4294967295, U32.shln(255, sh))))

def sh(+at: U32) -> Nat:
  U32.to_nat(U32.mul(U32.and(at, 3), 8))

def pack(xs: List<&2, U32>, +at: U32, a: Array<U32>) -> Array<U32>:
  match xs:
    case Nil{}: a
    case Con{v, t}:
      +i = U32.shrn(at, 2n)
      b = clear(Array.get(U32, a, i), i, sh(at))
      pack(t, U32.add(at, 1), put(Array.get(U32, b, i), i, v, sh(at)))

def len(xs: List<&2, U32>, +n: U32) -> U32:
  match xs:
    case Nil{}: n
    case Con{_, t}: len(t, U32.add(n, 1))

def codes(s: String) -> String:
  match s:
    case SNil{}: ""
    case SCon{Chr{c}, t}: U32.show(c) ++ " " ++ codes(t)

def one(+xs: List<&2, U32>) -> String:
  +txt = Utf8.text(xs)
  codes(txt) ++ "|" ++ said(Json.parse_octets(len(xs, 0), pack(xs, 0, Array.new(U32, 8n, 4294967295)))) ++ "|" ++
    said(Json.parse(txt)) ++ "|" ++
    codes(Utf8.text(Octets.octets(len(xs, 0), pack(xs, 0, Array.new(U32, 8n, 4294967295)))))

def lines(ls: List<&2, String>) -> IO(Unit):
  match ls:
    case Nil{}: IO.pure(Unit, Unit{})
    case Con{l, t}:
      do IO<Unit>:
        _u : Unit <- IO.print(one(nums(String.split(l, ' '))))
        lines(t)

def took.after(txt: String, closed: Unit) -> String:
  match closed:
    case Unit{}: txt

def took.text(pair: File & Result<&1, &1, U32 & String, String>) -> IO(String):
  (file, result) = pair
  do IO<String>:
    s : String <- IO.pass(String, result)
    closed : Unit <- File.close(file)
    return took.after(s, closed)

def read.n(pair: File & Result<&1, &1, U32 & String, U32>) -> IO(String):
  (file, result) = pair
  do IO<String>:
    n : U32 <- IO.pass(U32, result)
    p : File & Result<&1, &1, U32 & String, String> <- File.read(file, n)
    took.text(p)

def main() -> IO(Unit):
  do IO<Unit>:
    f : File <- IO.try(File, File.open("octets.txt", "r"))
    p : File & Result<&1, &1, U32 & String, U32> <- File.size(f)
    s : String <- read.n(p)
    lines(String.split(s, '\n'))
