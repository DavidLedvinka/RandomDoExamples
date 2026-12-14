import VersoBlog

open Verso Genre Blog
open Verso.Code.External

set_option verso.exampleProject ".."
set_option verso.exampleModule "RandomDoExamples.GamblersRuin"

#doc (Page) "Gambler’s ruin" =>

A gambler starts with $`a` coins, and wins or loses one coin at each round, with probability $`p` to win. They play until they have nothing left. Is ruin certain?

# The program

```anchor ruin
/-- Start with `a` coins and play until none is left, winning a coin with probability `p` and losing
one otherwise. Return the number of rounds played. -/
def ruin [MeasurableSpaceLoop m] [HasBernoulli m R] (p : R) (a : ℕ) : m ℕ := rdo
  let mut coins := a
  let mut rounds := 0
  while coins ≠ 0 rdo
    let win ← bernoulli (m := m) p
    coins := if win then coins + 1 else coins - 1
    rounds := rounds + 1
  return rounds
```

If the game is favorable, this loop may never end. In `Measure`, the total mass of a program is the probability that it returns, so here it is the probability of ruin.

# Simulation

::::html figure (class := "chart") («data-chart» := "ruin")
:::html figcaption
4,000 gamblers for each value of p, starting with 5 coins. The program itself would run forever for some of them, so the simulation stops when a gambler owns 100 coins. This matters only for p = 1/2, where 5% of the gamblers reach 100 coins first.
:::
::::

::::html figure (class := "chart") («data-chart» := "ruinPaths")
:::html figcaption
Thirty gamblers with p = 0.55, over 100 rounds.
:::
::::

# What is proved

:::htmlDiv (class := "theorem")
```anchorTerm ruin_apply_univ
theorem ruin_apply_univ {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) (a : ℕ) :
    ruin (m := Measure) p a Set.univ = ENNReal.ofReal (min 1 (((1 - p) / p) ^ a))
```
:::

This is the exact probability of ruin, for every $`p > 0`, and not only a bound. When the game is not favorable, the minimum is 1 and the gambler is ruined almost surely. In terms of programs, the loop terminates with probability 1:

:::htmlDiv (class := "theorem")
```anchorTerm isProbabilityMeasure_ruin
theorem isProbabilityMeasure_ruin {p : ℝ} (h0 : 0 < p) (hp : p ≤ 1 / 2) (a : ℕ) :
    IsProbabilityMeasure (ruin (m := Measure) p a)
```
:::

# How the proof goes

Write $`h(n)` for the probability of ruin from $`n` coins and $`r = (1 - p)/p`. Conditioning on the first round gives $`h(n+1) = p \, h(n+2) + (1-p) \, h(n)`, whose solutions with $`h(0) = 1` are $`h(n) = 1 - c \sum_{i < n} r^i`.

For $`r \ge 1` the sum is unbounded, so $`c = 0`. For $`r < 1`, the function $`r^n` does not change on average in a round, which gives the upper bound $`h(n) \le r^n`. In Lean, the tactic `vcgen` proves this bound, with this function as the invariant of the loop:

```anchor ruin_spec
/-- The probability of ruin is at most `((1 - p) / p) ^ a`. The invariant of the loop is this bound,
for the current number of coins. -/
lemma ruin_spec {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) (a : ℕ) :
    ⦃ atMost (ENNReal.ofReal (((1 - p) / p) ^ a)) ⦄ ruin (m := Measure) p a
      ⦃ fun _ ↦ exactly 1 ⦄ := by
  unfold ruin
  vcgen invariants
  · fun ruined (coins, _) ↦ atMost (if ruined then 1 else ENNReal.ofReal (((1 - p) / p) ^ coins))
```

So $`h(n)` tends to 0, which fixes $`c = 1 - r` and $`h(n) = r^n`.

# Feature: programs that may not return

:::::html div (id := "feature")
A program read in `Measure` is not always a probability measure: the missing mass is the probability that it never returns. But its mass is at most 1. The tactic `rdo_subprob` proves this by walking through the program, with no argument about termination:

```anchor ruin_apply_univ_le_one
/-- The program returns with probability at most `1`, whether or not its loop ends. -/
lemma ruin_apply_univ_le_one (p : ℝ) (a : ℕ) : ruin (m := Measure) p a Set.univ ≤ 1 := by
  rdo_subprob
```

A mass of exactly 1 means that the program returns almost surely. For a `while` loop, this needs an argument about the program, like the one above.
:::::

::::htmlDiv (class := "pager")
[Source](https://github.com/LeanMachineLearning/RandomDoExamples/blob/main/RandomDoExamples/GamblersRuin.lean)

[Next: A sequential test that may never stop](sequential-test/)
::::
