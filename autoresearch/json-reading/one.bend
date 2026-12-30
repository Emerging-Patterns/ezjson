import Base
def go(s: String, n: U32) -> U32:
  match s:
    case SNil{}: n
    case SCon{c, t}: go(t, U32.add(n, Char.to_u32(c)))
def main() -> IO(Unit):
  IO.print(U32.show(go("abc", 0)))
