![ezjson](https://raw.githubusercontent.com/Emerging-Patterns/.github/main/assets/banners/ezjson.png)

# ezjson

RFC 8259 JSON parser, builder, printer, and streaming cursor for [Bend 2](https://github.com/bendlang/bend).

See [docs/reference.md](docs/reference.md) for the full API.

## Install

### Bend (without ez)

Import directly from the Bend hub (`bend` fetches it on first run):

<!-- x-release-please-start-version -->
```bend
import ezjson@1.13.0.0/main.bend as Ezjson
```
<!-- x-release-please-end -->

<!-- x-release-please-start-version -->
Or pin by content hash using <https://hub.bend-lang.com/name/ezjson@1.13.0.0>.
<!-- x-release-please-end -->

### With ez

Easily install with [`ez`](https://github.com/Emerging-Patterns/ez):

```bash
ez add Emerging-Patterns/ezjson
```

## Usage

<!-- x-release-please-start-version -->
```bend
import ezjson@1.13.0.0/main.bend as Ezjson
import ezjson@1.13.0.0/src/value.bend as Value

def shown(got: Maybe<&2, Value.Json>) -> String:
  match got:
    case None{}:
      ""
    case Some{j}:
      Ezjson.print(j)

def compact(s: String) -> String:
  shown(Ezjson.parse(s))

def point() -> String:
  Ezjson.print(Ezjson.obj([("x", Ezjson.num("1")), ("y", Ezjson.num("-2")),
    ("name", Ezjson.str("a")), ("ok", Ezjson.bool(True{})),
    ("extra", Ezjson.null())]))
```
<!-- x-release-please-end -->
