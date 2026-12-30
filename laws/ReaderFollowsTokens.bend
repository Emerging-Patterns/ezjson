# `parse` reads a text in one walk (src/read.bend). What it gives is what the
# parser gives on the character lexer's tokens, for every text: a value where
# they make one, and none where they do not. src/lex.bend and src/parse.bend
# say what a token is and where it may stand, one at a time; the reader does
# both at once and keeps no tokens. Internal: a law about the reader holds it
# in place without making it interface
import Base
import ../src/value.bend as V
import ../src/parse.bend as Parse
import ../src/read.bend as Read

# LAW: the reader gives what the parser gives on the lexer's tokens
law reader_follows:
  for +txt: String
  {Read.parse(txt) == Parse.parse(txt) : Maybe<&2, V.Json>}
