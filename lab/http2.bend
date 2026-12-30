import Base
import ../ezhttp/src/http.bend as Http
import ../ezhttp/src/step.bend as Step
import ../ezhttp/src/next.bend as Next
import ../ezhttp/src/wirespec.bend as Spec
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


def bool(b: Bool) -> U32:
  match b:
    case True{}: 1
    case False{}: 0

def req(r: Http.Request) -> U32:
  match r:
    case Http.Bad{_}: 0
    case Http.Request{_m, _t, _h, b}: count(b, 0)

def bytes(r: Bytes.Bytes & U32) -> U32:
  (_b, n) = r
  n

def octets(r: Http.Request) -> U32:
  match r:
    case Http.Bad{_}: 0
    case Http.Request{_m, _t, _h, b}: bytes(Bytes.length(Bytes.from_string(b)))

def goes(n: Next.Next) -> U32:
  match n:
    case Next.Ends{}: 0
    case Next.Goes{_, l}: U32.add(1, count(l, 0))

def asked(h: Step.Heard) -> U32:
  match h:
    case Step.Asked{r, n}: U32.add(req(r), goes(n))
    case Step.Failed{_}: 0
    case Step.Late{_}: 0
    case Step.Over{}: 0

def handed(h: Step.Heard) -> U32:
  match h:
    case Step.Asked{+r, n}:
      U32.add(req(Step.step.text(r)), U32.add(goes(n), bytes(Bytes.length(Bytes.from_string(Step.step.octets(r))))))
    case Step.Failed{_}: 0
    case Step.Late{_}: 0
    case Step.Over{}: 0

def textual(r: Http.Request) -> U32:
  req(Step.step.text(r))

# 0 the copy alone, 1 its octets counted, 2 where the request stands, 3 cut
# and what is left, 4 cut alone, 5 all of it to what a handler gets
def stage.go(k: Nat, s: String) -> U32:
  match k:
    case 0n: count(s, 0)
    case 1n: U32.from_nat(Http.octs.len(s))
    case 2n: bool(Step.step.wait.done(Step.step.wait.of(s)))
    case 3n: asked(Step.step.asked(s))
    case 4n: req(Http.ask(s))
    case 5n+_: handed(Step.step.asked(s))

def stage.at(k: U32, s: String) -> U32:
  stage.go(U32.to_nat(k), s)

def stage(+k: U32, s: String) -> U32:
  stage.at(k, s)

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
