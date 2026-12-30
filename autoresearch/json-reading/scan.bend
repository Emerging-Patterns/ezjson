import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes

def special(+c: U32) -> Bool:
  Bool.or(U32.is_lt(c, 32), Bool.or(U32.is_eq(c, 34), U32.is_eq(c, 92)))

def mark(r: Array<U32> & U32) -> Array<U32> & Bool:
  (a, +c) = r
  (a, special(c))

def scan(f: Nat, r: Array<U32> & Bool, +i: U32) -> Array<U32> & U32:
  match f r:
    case _ Tuple{a, True{}}: (a, i)
    case 0n Tuple{a, False{}}: (a, i)
    case 1n+p Tuple{a, False{}}: scan(p, mark(Bytes.peek(a, U32.add(i, 1))), U32.add(i, 1))

def snd(r: Array<U32> & U32) -> U32:
  (_, i) = r
  i

def run(b: Bytes.Bytes) -> U32:
  Bytes.Bytes{len, a} = b
  snd(scan(U32.to_nat(len), (a, False{}), 0))
