import VersoBlog

open Verso Genre Blog
open Verso.Code.External

set_option verso.exampleProject ".."
set_option verso.exampleModule "RandomDoExamples.FairCoin"

#doc (Page) "Von Neumann’s fair coin" =>

How do you draw a fair coin from a biased one, without knowing the bias? Von Neumann’s answer is to flip the biased coin twice. If the two flips differ, return the first one. Otherwise, start again.

# The program

```anchor fairCoin
/-- Flip a coin of bias `p` twice, until the two flips differ, and return the first one. -/
def fairCoin [MeasurableSpaceLoop m] [HasBernoulli m R] (p : R) : m Bool := rdo
  repeat rdo
    let x ← bernoulli (m := m) p
    let y ← bernoulli (m := m) p
    if x != y then return x
```

# Simulation

::::html figure (class := "chart") («data-chart» := "fairCoin")
:::html figcaption
20,000 runs for each value of the bias, with floating-point numbers.
:::
::::

# What is proved

:::htmlDiv (class := "theorem")
```anchorTerm fairCoin_eq_bernoulli
theorem fairCoin_eq_bernoulli {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    fairCoin (m := Measure) p = bernoulli (1 / 2 : ℝ)
```
:::

For every bias strictly between 0 and 1, the program is exactly a fair coin. This is an equality of measures, so it also says that the program returns with probability 1, although no round is sure to be the last.

For a coin that always lands on the same side, the two flips never differ. The program runs forever, and its measure is zero:

:::htmlDiv (class := "theorem")
```anchorTerm fairCoin_eq_zero
theorem fairCoin_eq_zero {p : ℝ} (hp : p = 0 ∨ p = 1) : fairCoin (m := Measure) p = 0
```
:::

# How the proof goes

The program is rejection sampling on pairs of flips. The results $`(\mathrm{heads}, \mathrm{tails})` and $`(\mathrm{tails}, \mathrm{heads})` both have probability $`p (1 - p)`, so conditioned on the flips being different, each has probability $`1/2`.

# Feature: one program, two readings

:::::html div (id := "feature")
The monad `m` and the type of scalars `R` are parameters of the program, which asks only for what it uses. The class `HasBernoulli m R` says that `m` can flip a coin whose bias is in `R`, and `MeasurableSpaceLoop m` that it has unbounded loops. The theorem and the simulation are two choices of `m` and `R`:

```anchor readings
/-- With real numbers, in the monad `Measure`: for each bias, a measure on `Bool`. -/
noncomputable example : ℝ → Measure Bool := fairCoin (m := Measure)

/-- With floating-point numbers, in the monad `VariatesIO`: for each bias, a sampler. -/
example : Float → VariatesIO Bool := fairCoin (m := VariatesIO)
```

For `Measure`, `bernoulli` is the Bernoulli measure of Mathlib. For `VariatesIO`, it is a sampler of the library Variates.
:::::

::::htmlDiv (class := "pager")
[Source](https://github.com/LeanMachineLearning/RandomDoExamples/blob/main/RandomDoExamples/FairCoin.lean)

[Next: Marsaglia’s polar method](polar-method/)
::::
