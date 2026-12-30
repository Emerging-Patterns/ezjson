# Reading JSON from a request

Where the time of a body goes, from the socket to the value a handler gets, and
what was changed. `results.tsv` has every step with the ones that were
discarded; `programs/` has the programs that measured and compared them.

Net per body on one core, medians of 5 alternating rounds:

| step | 1 KB | 10 KB | 100 KB | 1 MB |
|---|---|---|---|---|
| ezjson 1.9.0 `parse` | 50 µs | 0.68 ms | 10.6 ms | 63 ms |
| one walk (ezjson #117) | 18 µs | 0.22 ms | 5.8 ms | 35 ms |
| from octets (ezjson #118) | 20 µs | 0.20 ms | 2.1 ms | 22 ms |
| ezhttp 0.38.0, its walks over the text | 97 µs | 0.66 ms | 6.2 ms | 67 ms |
| ezschema `read`, before | 92 µs | 0.96 ms | not measured | 113 ms |
| ezschema `read`, after (thalia #9) | 38 µs | 0.44 ms | not measured | 60 ms |

Every stage is linear in the size of the body.

The floor: a character of a text that is handed out costs 16 to 20 ns to build
and drop in the C runtime, and a token about 17 ns. What is left of reading a
body is that, and one cell or two for each value.
