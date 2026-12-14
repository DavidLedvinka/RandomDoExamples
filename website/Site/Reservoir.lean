import VersoBlog

open Verso Genre Blog
open Verso.Code.External

set_option verso.exampleProject ".."
set_option verso.exampleModule "RandomDoExamples.Reservoir"

#doc (Page) "Reservoir sampling" =>

Pick an element uniformly at random from a stream, when you do not know how long it is and can keep only one element in memory. Reservoir sampling replaces the element kept by the $`n`-th one with probability $`1/n`.

# The program

```anchor reservoir
/-- Read the stream `a :: xs` once and return one of its elements. The `n`-th element replaces the
one kept with probability `1 / n`. -/
def reservoir [HasUniformInterval m ℕ] (a : α) (xs : List α) : m α := rdo
  let mut kept := a
  let mut n := 1
  for x in xs rdo
    n := n + 1
    let i ← uniformInterval (m := m) 0 n
    if i = 0 then
      kept := x
  return kept
```

# Simulation

::::html figure (class := "chart") («data-chart» := "reservoir")
:::html figcaption
100,000 runs on a stream of ten elements.
:::
::::

# What is proved

:::htmlDiv (class := "theorem")
```anchorTerm reservoir_eq_sum_dirac
theorem reservoir_eq_sum_dirac {α : Type} [MeasurableSpace α] (a : α) (xs : List α) :
    reservoir (m := Measure) a xs =
      ((a :: xs).length : ℝ≥0∞)⁻¹ • ((a :: xs).map Measure.dirac).sum
```
:::

The output is the average of the Dirac masses at the elements of the stream, so each position has the same probability. The elements can be of any type, and may be repeated: an element that appears twice is twice as likely.

# How the proof goes

The loop has an invariant: after $`n` elements, the element kept counts for $`n` of them. If $`k` elements remain, the final law gives weight $`n / (n + k)` to the element kept and $`1 / (n + k)` to each of the others. The second note below shows how to write this invariant in the program, and how Lean uses it.

# Feature: mutable variables

:::::html div (id := "feature")
The `rdo` notation follows Lean’s `do` notation, with mutable variables, `for` and `while` loops, `break` and `return`. The mutable variables of a loop become its state, here the pair `(kept, n)`, and its body becomes a function of this state. So the program is a loop on this state by definition, and the lemma below is proved by `rfl`:

```anchor step
/-- The body of the loop, which reads `x` in the state `(kept, n)`. -/
noncomputable def step (x : α) (s : α × ℕ) : Measure (ForInStep (α × ℕ)) :=
  (uniformInterval 0 (s.2 + 1) : Measure ℕ).bind fun i ↦
    if i = 0 then Measure.dirac (.yield (x, s.2 + 1)) else Measure.dirac (.yield (s.1, s.2 + 1))

/-- The program, as a loop on the state `(kept, n)` started at `(a, 1)`. -/
lemma reservoir_eq_mForIn (a : α) (xs : List α) :
    reservoir (m := Measure) a xs = mForIn xs (a, 1) step >>=ₘ fun s ↦ mPure s.1 := rfl
```
:::::

# Feature: invariants and vcgen

:::::html div (id := "vcgen")
A loop invariant can be written in the program, in an `invariant` clause. For a program in `Measure`, it is a function of the state with values in $`[0, \infty]`. Here `Q` is any function of the elements, and the invariant is the expectation of `Q` at the end: the mean of $`n` copies of `Q kept` and of the values on the elements that remain.

```anchor reservoirWithInvariant
/-- `reservoir`, with the invariant of its loop. The invariant is the expectation of `Q` at the end,
from a state where `n` elements have been read and those of `rest` remain. -/
noncomputable def reservoirWithInvariant (Q : α → ℝ≥0∞) (a : α) (xs : List α) : Measure α := rdo
  let mut kept := a
  let mut n : ℕ := 1
  for x in xs
    invariant _ rest => (n * Q kept + (rest.map Q).sum) / (n + rest.length : ℝ≥0∞)
  rdo
    n := n + 1
    let i ← uniformInterval (m := Measure) 0 n
    if i = 0 then
      kept := x
  return kept

/-- The invariant does not change the program. -/
lemma reservoirWithInvariant_eq (Q : α → ℝ≥0∞) (a : α) (xs : List α) :
    reservoirWithInvariant Q a xs = reservoir a xs := rfl
```

A specification `Triple prog pre Q` says that the expectation of `Q` at the output of `prog` is at least `pre`. The last argument, here empty, is for exceptions. The tactic `vcgen` proves specifications. It walks through the program, reads the invariants, and uses the specifications of the draws:

```anchor reservoir_spec
/-- The expectation of `Q` under the output is at least the mean of `Q` over the stream. -/
theorem reservoir_spec {Q : α → ℝ≥0∞} (hQ : Measurable Q) (a : α) (xs : List α) :
    Triple (reservoirWithInvariant Q a xs) (((a :: xs).map Q).sum / (a :: xs).length) Q
      estack⟨⟩ := by
  unfold reservoirWithInvariant
  vcgen [uniformInterval_spec]
```

Click on `vcgen` in the code to see what it leaves: ten goals, which the rest of the proof closes. Three are about the invariant. It holds at the start, it gives the conclusion at the end, and one round preserves it. The others ask that functions are measurable.

The theorem follows. With the indicator function of an event for `Q`, the specification is a lower bound on the probability of this event. The bounds for an event and its complement add up to 1, and the probabilities to at most 1, so both bounds are equalities.

The `invariant` clauses and `vcgen` are still experimental in Lean.
:::::

::::htmlDiv (class := "pager")
[Source](https://github.com/LeanMachineLearning/RandomDoExamples/blob/main/RandomDoExamples/Reservoir.lean)

[Next: Gambler’s ruin](gamblers-ruin/)
::::
