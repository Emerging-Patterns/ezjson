# src/lazy: `stop` returns `val` when `cond` holds, and otherwise calls rest;
# `pick` calls one of two.
import Base

# `val` when `cond`, else what rest gives: the early exit of a search
def stop(-A: Type, cond: Bool, val: A, rest: Unit -> A) -> A:
  match cond:
    case True{}:
      val
    case False{}:
      rest(Unit{})

# what `yes` gives when `cond`, else what `no` gives: only that one is worked
# out
def pick(-A: Type, cond: Bool, yes: Unit -> A, no: Unit -> A) -> A:
  match cond:
    case True{}:
      yes(Unit{})
    case False{}:
      no(Unit{})
