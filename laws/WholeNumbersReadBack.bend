# The text of a whole number, as Base's `Nat.show` and `U32.show` write it, is
# a JSON number, and so is a `Nat`'s after a `-`: `num` of it is that number
# as written, never null. A U32 written this way is read back by `as_u32`.
import Base
import ../main.bend as Ezjson
import ../src/value.bend as V

# LAW: num of a Nat's text is that number
law nat_written:
  for +nn: Nat
  {Ezjson.num(Nat.show(nn)) == V.JNum{Nat.show(nn)} : V.Json}

# LAW: num of a Nat's text after a minus is that number
law minus_written:
  for +nn: Nat
  {Ezjson.num(SCon{'-', Nat.show(nn)}) == V.JNum{SCon{'-', Nat.show(nn)}} : V.Json}

# LAW: num of a U32's text is that number
law u32_written:
  for +nn: U32
  {Ezjson.num(U32.show(nn)) == V.JNum{U32.show(nn)} : V.Json}

# LAW: as_u32 reads back the U32 a number was written from
law u32_read_back:
  for +nn: U32
  {Ezjson.as_u32(Ezjson.num(U32.show(nn))) == Some{nn} : Maybe<&2, U32>}
