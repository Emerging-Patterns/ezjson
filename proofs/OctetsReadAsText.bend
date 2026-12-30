# proofs of laws/OctetsReadAsText.bend: those of src/facts/octets.bend, which a
# proof outside the package imports too
import Base
import ../laws/OctetsReadAsText.bend as Laws
import ../src/facts/octets.bend as Facts

def Laws.octets_read(len, words):
  Facts.octets_read(len, words)

def Laws.octet_at(words, at, word, e):
  Facts.octet_at(words, at, word, e)

def Laws.octets_from(len, words):
  Facts.octets_from(len, words)

def Laws.octets_none(got, at):
  Facts.octets_none(got, at)

def Laws.octets_next(left, words, octet, at):
  Facts.octets_next(left, words, octet, at)
