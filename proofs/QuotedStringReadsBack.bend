# proofs of laws/QuotedStringReadsBack.bend
import Base
import ../src/value.bend as V
import ../main.bend as Ezjson
import ../src/lex.bend as Lex
import ../src/parse.bend as Parse
import ./lemmas/PlainPrint.bend as Plain
import ../laws/QuotedStringReadsBack.bend as Laws
import ../laws/defs/CursorAndNumberRules.bend as D1
import ./lemmas/LexemeOrder.bend as M1
import ./lemmas/PrintedStringsParse.bend as M2
import ./lemmas/StringTokens.bend as M3
import ./lemmas/ReaderFeed.bend as Rd

def Laws.str_back(txt, h_sc, h_s):
  %Rd.told(Ezjson.print(V.JStr{txt})) : {D1.str_of(_) == Some{txt} : Maybe<&2, String>}
  +got = M1.fixs(String.to_list(txt))
  +ep = Plain.print_plain(V.JStr{txt})
  Equal.trans(Maybe<&2, String>, D1.str_of(Parse.parse(Ezjson.print(V.JStr{txt}))),
    D1.str_of(Parse.parse(Plain.quote(txt))), Some{txt},
    Equal.cong(String, Maybe<&2, String>, zz => D1.str_of(Parse.parse(zz)), Ezjson.print(V.JStr{txt}),
      Plain.quote(txt), ep),
    Equal.trans(Maybe<&2, String>, D1.str_of(Parse.parse(Plain.quote(txt))), Some{got}, Some{txt},
      M3.one_str(Lex.tokens(Plain.quote(txt)), got, M2.tokens_print(V.JStr{txt}, {==},
        Plain.as_short(Ezjson.print(V.JStr{txt}), Plain.quote(txt), ep, h_s))),
      Equal.cong(String, Maybe<&2, String>, xx => Some{xx}, got, txt, M2.fixs_id(txt, h_sc))))
