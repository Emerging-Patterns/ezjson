# `print` writes a value nested however deep on a stack that does not grow with
# it past 1,000 arrays and objects: what is deeper is written by a loop. What it
# writes is what the walk down the value writes (`print.onto`, which the other
# laws of printing are proved about).
import Base
import ../src/value.bend as V
import ../src/print.bend as Print

# LAW: the text of every value is the walk's
law deep_printed:
  for +val: V.Json
  {Print.print(val) == String.reverse.go(Print.print.onto(val, ""), "") : String}
