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

By induction on the rest of the stream, with the invariant of the loop: after $`n` elements, the element kept counts for $`n` of them. If $`k` elements remain, the final law gives weight $`n / (n + k)` to the element kept and $`1 / (n + k)` to each of the others.

::::htmlDiv (class := "pager")
[Source](https://github.com/LeanMachineLearning/RandomDoExamples/blob/main/RandomDoExamples/Reservoir.lean)

[Next: Gambler’s ruin](gamblers-ruin/)
::::
