import VersoBlog

open Verso Genre Blog
open Verso.Code.External

set_option verso.exampleProject ".."
set_option verso.exampleModule "RandomDoExamples.GaussianMechanism"

#doc (Page) "The Gaussian mechanism" =>

Publish a statistic of a data set without revealing whether a given person is in it. Differential privacy asks that adding or removing one person hardly changes the distribution of what is published. The Gaussian mechanism achieves this by adding noise.

# The program

```anchor noisySum
/-- The sum of the values of `xs`, clipped to `[0, 1]`, plus Gaussian noise of variance `v`. -/
def noisySum [HasGaussian m R V R] (v : V) (xs : List R) : m R := rdo
  let mut total := 0
  for x in xs rdo
    total := total + min 1 (max 0 x)
  let noise ← gaussian (m := m) (0 : R) v
  return total + noise
```

Each value is clipped to $`[0, 1]`, so that one person changes the sum by at most 1.

# Simulation

::::html figure (class := "chart") («data-chart» := "gaussianMechanism")
:::html figcaption
100,000 releases for each of two data sets that differ by one person, with noise of variance 4.
:::
::::

# What is proved

Two data sets are neighbors if one is the other with one more value:

```anchor Neighbors
/-- Two data sets are neighbors if one is the other with one more value, in any order. -/
def Neighbors {R : Type} (xs ys : List R) : Prop :=
  ∃ x, ys.Perm (x :: xs) ∨ xs.Perm (x :: ys)
```

On neighboring data sets, the probabilities of every event are close:

:::htmlDiv (class := "theorem")
```anchorTerm noisySum_private
theorem noisySum_private {v : ℝ≥0} (hv : v ≠ 0) {ε : ℝ} (hε : 1 / (2 * v) ≤ ε) {xs ys : List ℝ}
    (h : Neighbors xs ys) (A : Set ℝ) :
    noisySum (m := Measure) v xs A ≤
      ENNReal.ofReal (Real.exp ε) * noisySum (m := Measure) v ys A +
        ENNReal.ofReal (Real.exp (-(ε - 1 / (2 * v)) ^ 2 * v / 2))
```
:::

This is $`(\varepsilon, \delta)`-differential privacy, with $`\delta = \exp\left(-\tfrac{v}{2} \left(\varepsilon - \tfrac{1}{2v}\right)^2\right)`. In the simulation above, $`v = 4`: for $`\varepsilon = 2`, this gives $`\delta \approx 0.0009`.

The theorem is about exact real numbers. Samplers with floating-point numbers, like the one of the simulation, have known weaknesses for privacy, and the theorem does not apply to them.

# How the proof goes

The two outputs are Gaussians of the same variance, whose means differ by at most 1. The ratio of their densities is at most $`e^{\varepsilon}`, except on an event where the noise is large. The tail bound of sub-Gaussian variables shows that this event has probability at most $`\delta`.

David Ledvinka has a more general development for RandomDo, with vectors and calibrated noise: see the [pull request](https://github.com/LeanMachineLearning/RandomDo/pull/16).

# Feature: the distributions of Mathlib

:::::html div (id := "feature")
Read in `Measure`, a program is a measure of Mathlib, and so are the distributions that it draws from: `gaussian` is `gaussianReal`. The proof can then start by computing the law of the program.

```anchor clippedSum
/-- The sum of the clipped values. -/
noncomputable def clippedSum (xs : List ℝ) : ℝ := (xs.map fun x ↦ min 1 (max 0 x)).sum
```

:::htmlDiv (class := "theorem")
```anchorTerm noisySum_eq_gaussianReal
lemma noisySum_eq_gaussianReal (v : ℝ≥0) (xs : List ℝ) :
    noisySum (m := Measure) v xs = gaussianReal (clippedSum xs) v
```
:::

After this lemma, the proof is about two Gaussian distributions, and no longer about a program.
:::::

::::htmlDiv (class := "pager")
[Source](https://github.com/LeanMachineLearning/RandomDoExamples/blob/main/RandomDoExamples/GaussianMechanism.lean)
::::
