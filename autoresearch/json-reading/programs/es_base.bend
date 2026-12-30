import Base
import ezjson@1.8.0.0/main.bend as Json
import ezjson@1.8.0.0/src/value.bend as V
import ./thalia-base/libs/ezschema/main.bend as T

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

def Item() -> T.Shape():
  T.named("Item", T.record([
    T.field("id", T.between(0, 1000000)),
    T.optional("name", "", T.text()),
    T.optional("active", "", T.flag()),
    T.optional("tags", "", T.list(T.text())),
    T.optional("profile", "", T.record([
      T.field("score", T.whole()),
      T.optional("note", "", T.text())]))]))

def Body() -> T.Shape():
  T.record([T.field("items", T.list(Item()))])

def ids(items: List<&2, T.Of(Item())>, +n: U32) -> U32:
  match items:
    case Nil{}: n
    case Con{(id, _), more}: ids(more, U32.add(n, id))

def count(s: String, n: U32) -> U32:
  match s:
    case SNil{}: n
    case SCon{_, t}: count(t, U32.add(n, 1))

def errs(xs: List<&2, V.Json>, +n: U32) -> U32:
  match xs:
    case Nil{}: n
    case Con{_, t}: errs(t, U32.add(n, 1))

def told(r: Result<&2, &2, List<&2, V.Json>, T.Of(Body())>) -> U32:
  match r:
    case Done{(items, _)}: ids(items, 0)
    case Fail{errors}: U32.sub(0, errs(errors, 0))

def is.some(j: Maybe<&2, V.Json>) -> U32:
  match j:
    case Some{_}: 1
    case None{}: 0

def stage.at(a: Bool, b: Bool, s: String) -> U32:
  match a b:
    case True{} _: count(s, 0)
    case False{} True{}: is.some(Json.parse(s))
    case False{} False{}: told(T.parse(Body(), s))

def stage(+k: U32, s: String) -> U32:
  stage.at(U32.is_eq(k, 0), U32.is_eq(k, 1), s)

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
