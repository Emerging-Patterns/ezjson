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
    T.field("id", T.between(3, 1000)),
    T.optional("name", "", T.text()),
    T.optional("active", "", T.flag()),
    T.or("kind", "", T.one_of(["a", "b", "c"]), "b"),
    T.optional("tags", "", T.list(T.nullable(T.text()))),
    T.optional("at", "", T.integer()),
    T.optional("size", "", T.decimal()),
    T.optional("more", "", T.object()),
    T.optional("any", "", T.any()),
    T.needed("in", "", T.record([
      T.field("score", T.whole()),
      T.optional("note", "", T.text())]))]))

def Body() -> T.Shape():
  T.record([T.field("items", T.list(Item()))])

def told(r: Result<&2, &2, List<&2, V.Json>, T.Of(Body())>) -> String:
  match r:
    case Done{value}: "ok " ++ T.print(Body(), value)
    case Fail{errors}: "no " ++ Json.print(Json.arr(errors))

def each(ls: List<&2, String>) -> IO(Unit):
  match ls:
    case Nil{}: IO.pure(Unit, Unit{})
    case Con{l, more}: IO.bind(Unit, Unit, IO.print(told(T.parse(Body(), l))), _u => each(more))

def args(xs: List<String>) -> IO(Unit):
  match xs:
    case Con{_, Con{path, _}}:
      do IO<Unit>:
        s : String <- read.text(path)
        each(String.split(s, '\n'))
    case _: IO.print("file")

def main() -> IO(Unit):
  do IO<Unit>:
    xs : List<String> <- IO.args()
    args(xs)
