import Base
import ../ezjson/main.bend as Json
import ../ezjson/src/value.bend as V

def said(m: Maybe<&2, V.Json>) -> String:
  match m:
    case None{}: "-"
    case Some{v}: Json.print(v)

def lines(ls: List<&2, String>) -> IO(Unit):
  match ls:
    case Nil{}: IO.pure(Unit, Unit{})
    case Con{l, t}:
      do IO<Unit>:
        _u : Unit <- IO.print(said(Json.parse(l)))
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
    f : File <- IO.try(File, File.open("fuzz.txt", "r"))
    p : File & Result<&1, &1, U32 & String, U32> <- File.size(f)
    s : String <- read.n(p)
    lines(String.split(s, '\n'))
