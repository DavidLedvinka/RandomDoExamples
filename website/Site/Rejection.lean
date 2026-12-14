import VersoBlog

open Verso Genre Blog
open Verso.Code.External

set_option verso.exampleProject ".."
set_option verso.exampleModule "RandomDoExamples.Rejection"

#doc (Page) "Rejection sampling" =>

Rejection sampling draws from a distribution that is easy to sample, and keeps the first value that satisfies a condition. It turns any sampler into a sampler for a conditional distribution.

# The program

```anchor rejection
/-- Draw from `draw` until `accept` holds, and return the accepted value. -/
def rejection [MeasurableSpaceLoop m] [Inhabited α] (draw : m α) (accept : α → Bool) : m α := rdo
  repeat rdo
    let x ← draw
    if accept x then return x
```

Here `m` is any monad that can draw and loop, and `draw` is itself a program. Nothing bounds the number of rounds: this is a `repeat` loop, left by `return`.

# Simulation

::::html figure (class := "chart") («data-chart» := "rejection")
:::html figcaption
100,000 runs with floating-point numbers. The program draws from a standard Gaussian until the value is larger than 1.
:::
::::

# What is proved

:::htmlDiv (class := "theorem")
```anchorTerm rejection_eq_cond
theorem rejection_eq_cond {α : Type} [MeasurableSpace α] [Inhabited α] (μ : Measure α)
    [IsProbabilityMeasure μ] {accept : α → Bool} (h : Measurable accept) :
    rejection μ accept = μ[|{x | accept x}]
```
:::

With `m := Measure`, the program is the measure `μ` conditioned on the set of accepted values: `μ[|A]` is Mathlib’s notation for $`\mu(\,\cdot \cap A) / \mu(A)`. If no value can be accepted, both sides are the zero measure, since the program never returns.

# How the proof goes

Let $`A` be the set of accepted values. The loop accepts at round $`n + 1` with the measure $`(1 - \mu(A))^n \, \mu(\,\cdot \cap A)`. A loop in `Measure` is the sum of these measures over $`n`, and the geometric series gives the factor $`1 / \mu(A)`. The same lemma, `Measure.loop_reject`, proves the next two examples.

# Feature: unbounded loops

:::::html div (id := "feature")
In `Measure`, a `repeat` or `while` loop is the sum, over $`n`, of the laws of the runs that leave it at round $`n`. Such a loop needs no termination proof, and its mass is the probability that it ends. The lemma behind the theorem above is about any loop whose rounds are independent and identical:

:::htmlDiv (class := "theorem")
```anchorTerm loop_reject
theorem loop_reject (ρ : Measure Ω) [IsProbabilityMeasure ρ] {p : Ω → Prop} [DecidablePred p]
    (hp : MeasurableSet {x | p x}) {h : Ω → σ} (hh : Measurable h) (b : σ) :
    loop (fun _ ↦ ρ.bind fun x ↦
      if p x then dirac (ForInStep.done (h x)) else dirac (ForInStep.yield b)) b =
      (ρ[|{x | p x}]).map h
```
:::

Here `ForInStep.done` leaves the loop with a value, and `ForInStep.yield` goes to the next round.
:::::

::::htmlDiv (class := "pager")
[Source](https://github.com/LeanMachineLearning/RandomDoExamples/blob/main/RandomDoExamples/Rejection.lean)

[Next: Von Neumann’s fair coin](fair-coin/)
::::
