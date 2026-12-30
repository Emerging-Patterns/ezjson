import Base
import ../ezjson/main.bend as Json
import ../ezjson/src/value.bend as V
import ../ezjson/src/lex.bend as Lex
import ./own.bend as Own
import ./arr2.bend as Arr
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes

def arg.go(mb: Maybe<&2, U32>) -> U32:
  match mb:
    case Some{n}: n
    case None{}: 0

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

def read.text(path: String) -> IO(String):
  do IO<String>:
    f : File <- IO.try(File, File.open(path, "r"))
    p : File & Result<&1, &1, U32 & String, U32> <- File.size(f)
    read.n(p)

# a fresh copy, nobody else holds it
def rev(s: String, acc: String) -> String:
  match s:
    case SNil{}: acc
    case SCon{c, t}: rev(t, SCon{c, acc})

def fresh(s: String) -> String:
  rev(rev(s, ""), "")

def count(s: String, n: U32) -> U32:
  match s:
    case SNil{}: n
    case SCon{Chr{c}, t}: count(t, U32.add(n, U32.and(c, 1)))

def toks(ts: List<&2, Lex.Tok>, +n: U32) -> U32:
  match ts:
    case Nil{}: n
    case Con{_, t}: toks(t, U32.add(n, 1))

def lexed(r: Maybe<&2, List<&2, Lex.Tok>>) -> U32:
  match r:
    case None{}: 7
    case Some{ts}: toks(ts, 0)

def id.num(raw: Maybe<&2, String>) -> U32:
  match raw:
    case None{}: 0
    case Some{r}: arg.go(U32.read(r))

def ids(items: List<&2, V.Json>, +n: U32) -> U32:
  match items:
    case Nil{}: n
    case Con{it, t}: ids(t, U32.add(n, id.num(Json.as_num(Json.get(it, "id")))))

def items.of(j: V.Json) -> U32:
  ids(Json.items(j), 0)

def read.of(j: Maybe<&2, V.Json>) -> U32:
  match j:
    case None{}: 0
    case Some{j}: items.of(Json.get(j, "items"))

def is.some(j: Maybe<&2, V.Json>) -> U32:
  match j:
    case None{}: 0
    case Some{j}: 1

def is.some2(j: Maybe<&2, Arr.J>) -> U32:
  match j:
    case None{}: 0
    case Some{j}: 1

def blen(r: Bytes.Bytes & U32) -> U32:
  (_, n) = r
  n

def stage.at(a: Bool, b: Bool, c: Bool, s: String) -> U32:
  match a b c:
    case True{} _ _: count(s, 0)
    case False{} True{} _: blen(Bytes.length(Bytes.from_string(s)))
    case False{} False{} True{}: is.some2(Arr.parse(Bytes.from_string(s)))
    case False{} False{} False{}: is.some2(Arr.parse(Bytes.from_string(s)))

def stage(+k: U32, s: String) -> U32:
  stage.at(U32.is_eq(k, 0), U32.is_eq(k, 1), U32.is_eq(k, 2), s)

def loop(n: Nat, +k: U32, +s: String, +sum: U32) -> U32:
  match n:
    case 0n: sum
    case 1n+p: loop(p, k, s, U32.add(sum, stage(k, fresh(s))))

def shown(+a: Nat, sum: U32, b: IO(Nat)) -> IO(Unit):
  IO.bind(Nat, Unit, b, b => IO.print(Nat.show(Nat.sub(b, a)) ++ " " ++ U32.show(sum)))

def go(k: U32, n: U32, s: String) -> IO(Unit):
  do IO<Unit>:
    a : Nat <- IO.now()
    shown(a, loop(U32.to_nat(n), k, s, 0), IO.now())

def args(xs: List<String>) -> IO(Unit):
  match xs:
    case Con{_, Con{k, Con{n, Con{path, _}}}}:
      do IO<Unit>:
        s : String <- read.text(path)
        go(arg.go(U32.read(k)), arg.go(U32.read(n)), s)
    case _: IO.print("stage count file")

def main() -> IO(Unit):
  do IO<Unit>:
    xs : List<String> <- IO.args()
    args(xs)
