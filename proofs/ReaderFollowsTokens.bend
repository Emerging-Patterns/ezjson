# proofs of laws/ReaderFollowsTokens.bend
import Base
import ../src/value.bend as V
import ../src/parse.bend as Parse
import ../src/read.bend as Read
import ../laws/ReaderFollowsTokens.bend as Laws
import ./lemmas/ReaderFeed.bend as M1

def Laws.reader_follows(txt):
  Equal.sym(Maybe<&2, V.Json>, Parse.parse(txt), Read.parse(txt), M1.told(txt))
