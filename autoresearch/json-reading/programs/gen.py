"""Writes the inputs: arrays of 10, 100, 1000 and 10000 records as compact JSON,
and three texts of one kind of token each. Prints each size and the sum of its ids."""
import json


def record(i):
    k = i % 100
    return {
        "id": 100000 + i,
        "name": f"User {k}",
        "active": k % 2 == 0,
        "tags": ["api", "benchmark"],
        "profile": {"score": k, "note": None},
    }


def put(name, value):
    text = json.dumps(value, separators=(",", ":"))
    with open(f"{name}.json", "w") as out:
        out.write(text)
    return len(text)


for name, n in (("1k", 10), ("10k", 100), ("100k", 1000), ("1m", 10000)):
    size = put(f"b{name}", {"items": [record(i) for i in range(n)]})
    print(name, size, sum(100000 + i for i in range(n)))

put("s", "abcdefghij" * 1000)
put("p", [[] for _ in range(3333)])
put("n", [123456789] * 1000)
