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

The loop has an invariant: after $`n` elements, the element kept counts for $`n` of them. If $`k` elements remain, the final law gives weight $`n / (n + k)` to the element kept and $`1 / (n + k)` to each of the others. The second note below shows how Lean uses this invariant.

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

# Feature: specifications and vcgen

:::::html div (id := "vcgen")
A specification `⦃ exactly c ⦄ prog ⦃ fun x ↦ exactly (Q x) ⦄` says that the expectation of `Q` at the output of `prog` is `c`. The tactic `vcgen` proves specifications. It walks through the program, and takes an invariant for each loop. Here, the invariant is the expectation of `Q` at the end, from a state where `n` elements have been read and those of `rest` remain. It is the mean of $`n` copies of `Q kept` and of the values of `Q` on `rest`.

```anchor reservoir_spec
/-- The expectation of `Q` under the output is the mean of `Q` over the stream. -/
theorem reservoir_spec {Q : α → ℝ≥0∞} (hQ : Measurable Q) (a : α) (xs : List α) :
    ⦃ exactly (((a :: xs).map Q).sum / (a :: xs).length) ⦄ reservoir (m := Measure) a xs
      ⦃ fun x ↦ exactly (Q x) ⦄ := by
  unfold reservoir
  vcgen invariants
  · fun _ rest (kept, n) ↦
      ⌜n ≠ 0⌝ ⊓ exactly ((n * Q kept + (rest.map Q).sum) / (n + rest.length))
```

The condition `⌜n ≠ 0⌝` is an ordinary property of the state, and `⊓` is a conjunction. Click on `vcgen` in the code to see the goals that it leaves, which the rest of the proof closes. A few are about the invariant: it holds at the start, one round preserves it, and it gives the conclusion at the end. The others ask that functions are measurable.

The theorem follows, because two measures that give the same expectation to every function are equal.

A specification can also be a lower bound, with `atLeast`, or an upper bound, with `atMost`. See [ε-greedy](epsilon-greedy/) and the [sequential test](sequential-test/#feature). The tactic `vcgen` is still experimental in Lean.
:::::

::::htmlDiv (class := "pager")
[Source](https://github.com/LeanMachineLearning/RandomDoExamples/blob/main/RandomDoExamples/Reservoir.lean)

[Next: Gambler’s ruin](gamblers-ruin/)
::::
