# ezjson reference

## Values, builders, and accessors

- **Parse & print:** `parse` returns `Maybe<&2, Value.Json>` (import `src/value.bend` to name `Value.Json`). `print` writes compact JSON; `pretty` writes 2-space indented JSON (`JSON.stringify(v, null, 2)`). Lone surrogates read/write as `U+FFFD`. Numbers preserve their original spelling; `num` returns `null` for non-JSON numbers.
- **From octets:** `parse_octets(len, words)` reads the UTF-8 octets of a JSON text packed four to a word (the first in a word's low bits), and gives what `parse` gives on their text. What is not UTF-8 is read as `U+FFFD`, one for each maximal subpart.
- **Builders:** `null`, `bool`, `str`, `num`, `arr`, `obj`, `arr_of(~T, ~encode, xs)`.
- **Accessors:** `get` (first match for repeated keys), `set(val, key, new)` (updates in place or appends), `has`, `get_or`, `at`, `len`, `items`, `members`, `is_arr`, `is_obj`.
- **Missing against null:** `get` gives null both for a missing key and for a key whose value is null. `get_or(val, key, default)` gives `default` only when there is no such key (or `val` is not an object). `has` answers the question alone.
- **Typed readers:** `as_bool`, `as_str`, `as_num`, `as_u32`, `as_f32`, `as_list(~T, ~decode, val)` (returns `None` if not an array or if any element fails).

<!--- group doccmd[all]: start -->

<!--- invisible-code-block: bend
import Base
import ezjson@X.Y.Z.0/main.bend as Ezjson
import ezjson@X.Y.Z.0/src/value.bend as Value
import ezjson@X.Y.Z.0/src/pull.bend as Pull
-->

```bend
# on {"nick":null}
#   get(doc, "nick")               null
#   get(doc, "age")                null
#   get_or(doc, "nick", num("0"))  null
#   get_or(doc, "age", num("0"))   0
def age(doc: Value.Json) -> Value.Json:
  Ezjson.get_or(doc, "age", Ezjson.num("0"))
```

<!--- invisible-code-block: bend
def nick() -> Value.Json:
  Ezjson.obj([("nick", Ezjson.null())])

law get_null:
  {Ezjson.get(nick(), "nick") == Ezjson.null() : Value.Json}
def get_null():
  {==}

law get_missing:
  {Ezjson.get(nick(), "age") == Ezjson.null() : Value.Json}
def get_missing():
  {==}

law get_or_null:
  {Ezjson.get_or(nick(), "nick", Ezjson.num("0")) == Ezjson.null() : Value.Json}
def get_or_null():
  {==}

law get_or_missing:
  {age(nick()) == Ezjson.num("0") : Value.Json}
def get_or_missing():
  {==}
-->

```bend
def names(doc: Value.Json) -> Maybe<&2, List<&2, String>>:
  Ezjson.as_list(~String, ~(user => Ezjson.as_str(Ezjson.get(user, "name"))), Ezjson.get(doc, "users"))
```

## Number formatting

- `num.fixed(s, n)` — exact decimal rounding (half-to-even on decimal digits, never via binary float) to `n` decimal places; returns `None` for invalid JSON numbers.
- `num.js(s)` — ECMA-262 / `JSON.stringify` / RFC 8785 canonical decimal formatting (`1.50` → `1.5`, `-0.0` → `0`, `1e21` → `1e+21`).

## Streaming pull cursor

For large documents, use `cursor` (import `src/pull.bend`) to stream events without building a tree:

- `next(cur)` returns `(Pull.Ev & Pull.Cur)`.
- `skip(cur)` drops the next scalar, array, or object without allocating it.
- `text(ev)` copies an owned string from a string/key/number event (`Pull.EStrS`, `Pull.EKeyS`, `Pull.ENum`).

```bend
def owned.go(step: (Pull.Ev & Pull.Cur)) -> (String & Pull.Cur):
  (ev, rest) = step
  (Maybe.default(&2, String, Ezjson.text(ev), ""), Ezjson.skip(rest))

def owned(cur: Pull.Cur) -> (String & Pull.Cur):
  owned.go(Ezjson.next(cur))
```

<!--- group doccmd[all]: end -->

## In a proof

`src/facts.bend` has laws of ezjson's values with their proofs, for a proof of your own to use. `V` is `src/value.bend`:

| Fact | What it says |
| :-- | :-- |
| `items_arr(xs)` | `items` of `arr(xs)` is `xs` |
| `key_eq(a, b)` | a key search compares as `String.eq` does |
| `get_pair(name, val, rest, key)` | `get` reads the first pair when `String.eq(name, key)`, else the rest |
| `has_pair(name, val, rest, key)` | `has`, in the same way |
| `num_keeps(s, ok)` | `num(s)` is that number when `num.ok(s)` |
| `num_whole(n)` | `num(Nat.show(n))` is that number, not `null` |
| `num_below(n)` | the same with a `-` before it |

```bend
import ezjson@X.Y.Z.0/src/facts.bend as Facts
import ezjson@X.Y.Z.0/src/value.bend as V

law length_kept:
  for +xs: List<&2, V.Json>
  {List.length(&2, V.Json, V.items(V.arr(xs))) == List.length(&2, V.Json, xs) : Nat}

def length_kept(xs):
  Equal.cong(List<&2, V.Json>, Nat, ys => List.length(&2, V.Json, ys), V.items(V.arr(xs)), xs, Facts.items_arr(xs))
```

`src/facts/octets.bend` has the same for reading: how `parse_octets` and `parse` go. A project that only imports `main.bend` neither checks nor builds it.

| Fact | What it says |
| :-- | :-- |
| `octets_read(len, words)` | `parse_octets(len, words)` is `parse` of the octets' decoded text |
| `parse_runs(txt)` | `parse(txt)` is `Read.run` over the text from its start state (`src/read.bend`) |
| `run_next(ch, rest, rd)` | a run feeds `ch` to the state with `Read.feed`, then runs over `rest` |
| `run_end(rd)` | at the end of the text the value is `Read.finish.word(rd)` |
| `text_ascii(octet, rest, low)` | an octet under 128 decodes to its character, before the text of `rest` |
| `octets_from`, `octets_none`, `octets_next`, `octet_at` | `Octets.octets` walked place by place (`src/octets.bend`) |
| `peek_keeps(words, at)` | `Octets.peek(words, at)` gives the words back as they were, with the octet `octet(words, at)` |
| `run_plain(left, words, at)` | what `Octets.run.str` passes over, as `Passed` says it: plain ASCII text characters (no quote, backslash or control character), those of `Octets.octets.go` before where it ended, and `Octets.copy` of them is their `Utf8.text`; the words are as they were |
| `run_append(a, b, rd)` | `Read.run` over `a ++ b` is `Read.run` over `b` from `Octets.feed(a, rd)` |
| `text_step(octet, rest, st, chars, next, e)` | when `Utf8.step(st, octet)` gives `chars` and `next`, `Utf8.text.go(octet <> rest, st)` is `chars`, then the text of `rest` from `next` |

```bend
import ezjson@X.Y.Z.0/src/facts/octets.bend as Octs
```

In both files, only what is marked `LAW:` is a guarantee, with the defs those laws say things with (`octet`, `Plain`, `Stop`, `Passed`). The other defs, and everything in `src/facts/octets/` and `src/facts/words.bend`, are lemmas that may change in any release.

## Specification & scale checks

- Proved RFC 8259 conformance and def guarantees live in [LAWS.bend](../LAWS.bend) / [laws/](../laws/) / [proofs/](../proofs/) (`bend PROOF.bend` prints `ALL PROOFS CHECK`).
- `scale/` tests streaming pull-walks over 32,000+ row documents.
