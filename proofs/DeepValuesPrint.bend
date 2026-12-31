# proofs of laws/DeepValuesPrint.bend
import Base
import ../laws/DeepValuesPrint.bend as Laws
import ../src/print.bend as Print
import ./lemmas/DeepPrint.bend as Deep

def Laws.deep_printed(val):
  Equal.cong(String, String, x => String.reverse.go(x, ""),
    Print.print.down(Print.print.fuel(val), 1000n, val, ""), Print.print.onto(val, ""),
    Deep.down_same(Print.print.fuel(val), 1000n, val, ""))
