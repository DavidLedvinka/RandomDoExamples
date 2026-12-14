import VersoBlog

open Verso Genre Blog
open Verso.Code.External

set_option verso.exampleProject ".."
set_option verso.exampleModule "RandomDoExamples.PolarMethod"

#doc (Page) "Marsaglia’s polar method" =>

The polar method turns uniform random numbers into Gaussian ones. Draw a point uniformly in a square until it falls in the unit disc, then move it away from the center by the right factor. The two coordinates are independent standard Gaussians.

# The program

```anchor polarMethod
/-- Draw a point uniformly in the square until it is in the unit disc, then rescale it. -/
def polarMethod [MeasurableSpaceLoop m] [Inhabited R] [HasUniformInterval m R] : m (R × R) := rdo
  repeat rdo
    let u ← uniformInterval (m := m) (-1 : R) 1
    let v ← uniformInterval (m := m) (-1 : R) 1
    let s := u * u + v * v
    if 0 < s ∧ s < 1 then
      let c := sqrt (-2 * log s / s)
      return (u * c, v * c)
```

The type `R` of scalars is `ℝ` in the theorem and `Float` in the simulation. The program needs a logarithm and a square root, but no trigonometric function.

# Simulation

::::html figure (class := "chart") («data-chart» := "polar")
:::html figcaption
100,000 runs with floating-point numbers: the first of the two numbers returned.
:::
::::

::::html figure (class := "chart") («data-chart» := "polarPoints")
:::html figcaption
The pairs returned by the first 1,500 runs. Their cloud has no preferred direction, as for two independent Gaussians of the same variance.
:::
::::

# What is proved

:::htmlDiv (class := "theorem")
```anchorTerm polarMethod_eq_prod_gaussianReal
theorem polarMethod_eq_prod_gaussianReal :
    polarMethod (m := Measure) = (gaussianReal 0 1).prod (gaussianReal 0 1)
```
:::

The output is exactly a pair of independent standard Gaussians: the measure on the right is the product of two copies of $`\mathcal{N}(0, 1)`.

# How the proof goes

By the rejection sampling lemma, the point kept is uniform on the disc. In polar coordinates $`(r, \theta)`, the program sends it to the point of angle $`\theta` and radius $`t = \sqrt{-4 \log r}`. The change of variables $`r = e^{-t^2/4}` turns the density $`r \, \mathrm{d}r \, \mathrm{d}\theta` into $`\tfrac{t}{2} e^{-t^2/2} \, \mathrm{d}t \, \mathrm{d}\theta`, which is a multiple of the Gaussian density on the plane in polar coordinates.

# Feature: abstract scalars

:::::html div (id := "feature")
The class `Scalar R` gives to `R` the arithmetic operations, the numerals, and the functions `exp`, `log` and `sqrt`. It has no axioms, because floating-point numbers satisfy few of them. With `R := ℝ`, these are the functions of Mathlib, so its theorems on integrals and changes of variables apply to the program. With `R := Float`, they are those of Lean’s `Float`, and the program runs.
:::::

::::htmlDiv (class := "pager")
[Source](https://github.com/LeanMachineLearning/RandomDoExamples/blob/main/RandomDoExamples/PolarMethod.lean)

[Next: Reservoir sampling](reservoir/)
::::
