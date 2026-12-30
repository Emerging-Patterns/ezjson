import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ./EZ/main.bend as Http
import ./EZ/src/http.bend as Msg
import ./EZ/src/server.bend as Server

def fields(hs: List<&2, Msg.Header>) -> String:
  match hs:
    case Nil{}: ""
    case Con{Msg.H{n, v}, t}: n ++ "=" ++ v ++ ";" ++ fields(t)

def counted(head: String, body: String, r: Bytes.Bytes & U32) -> Server.Answer:
  (b, n) = r
  Http.text_reply(200, [], head ++ "|" ++ body ++ "|" ++ U32.show(n) ++ "|" ++ Bytes.to_string(b))

# all a handler gets, written back
def handle(_c: Unit, req: Server.Req) -> IO(Server.Answer):
  Server.Req{m, t, hs, body, b} = req
  IO.pure(Server.Answer, counted(m ++ " " ++ t ++ " " ++ fields(hs), body, Bytes.length(b)))

def port(xs: List<String>) -> U32:
  match xs:
    case Con{_, Con{p, _}}: Maybe.default(&2, U32, U32.read(p), 3100)
    case _: 3100

@unsafe def main() -> IO(Unit):
  do IO<Unit>:
    xs : List<String> <- IO.args()
    Http.http.serve_forever_opts(~Unit, ~handle, Unit{}, "127.0.0.1", port(xs), 0, 700)
