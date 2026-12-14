/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import RandomDoExamples.ForRandomDo

import Lean.Elab.Tactic.VCGen

/-!
# Reservoir sampling

Reservoir sampling draws an element uniformly from a stream whose length is not known in advance,
keeping a single element in memory: the `n`-th element replaces the one kept with probability
`1 / n`.

## Main definitions

* `reservoir`: the program.
* `reservoirWithInvariant`: the same program at `Measure`, with the invariant of its loop.

## Main statements

* `reservoir_spec`: the expectation of a function of the output is at least its mean over the
  stream. The proof uses the tactic `vcgen`, which reads the invariant in the program.
* `reservoir_eq_sum_dirac`: each element of the stream is returned with the same probability.

## Implementation notes

The `invariant` clauses and the tactic `vcgen` are experimental in Lean, hence the two options.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Distributions Std.WP
open scoped ENNReal

set_option experimental.intrinsic true
set_option experimental.vcgen true

section Program

variable {m : (α : Type) → [MeasurableSpace α] → Type} [MeasurableSpaceMonad m]
  {α : Type} [MeasurableSpace α]

-- ANCHOR: reservoir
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
-- ANCHOR_END: reservoir

end Program

namespace Reservoir

variable {α : Type} [MeasurableSpace α]

-- ANCHOR: step
/-- The body of the loop, which reads `x` in the state `(kept, n)`. -/
noncomputable def step (x : α) (s : α × ℕ) : Measure (ForInStep (α × ℕ)) :=
  (uniformInterval 0 (s.2 + 1) : Measure ℕ).bind fun i ↦
    if i = 0 then Measure.dirac (.yield (x, s.2 + 1)) else Measure.dirac (.yield (s.1, s.2 + 1))

/-- The program, as a loop on the state `(kept, n)` started at `(a, 1)`. -/
lemma reservoir_eq_mForIn (a : α) (xs : List α) :
    reservoir (m := Measure) a xs = mForIn xs (a, 1) step >>=ₘ fun s ↦ mPure s.1 := rfl
-- ANCHOR_END: step

-- ANCHOR: reservoirWithInvariant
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
-- ANCHOR_END: reservoirWithInvariant

/-- The invariant is preserved by a round that reads an element with value `q`, when the element
kept has value `k` and the remaining ones have sum `S`. -/
lemma invariant_le (n l : ℕ) (q k S : ℝ≥0∞) :
    (n * k + (q + S)) / (n + (l + 1 : ℕ)) ≤
      (∑ i ∈ Finset.range (n + 1), if i = 0 then ((n + 1 : ℕ) * q + S) / ((n + 1 : ℕ) + l)
        else ((n + 1 : ℕ) * k + S) / ((n + 1 : ℕ) + l)) / (n + 1 : ℕ) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, ite_true, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, ENNReal.div_eq_inv_mul]
  push_cast
  refine le_of_eq ?_
  calc _ = ((n : ℝ≥0∞) + 1)⁻¹ * (n + 1) * ((n + (l + 1) : ℝ≥0∞)⁻¹ * (n * k + (q + S))) := by
        rw [ENNReal.inv_mul_cancel (by simp) (by finiteness), one_mul]
    _ = _ := by rw [show (n : ℝ≥0∞) + (l + 1) = n + 1 + l by ring]; ring

-- ANCHOR: reservoir_spec
/-- The expectation of `Q` under the output is at least the mean of `Q` over the stream. -/
theorem reservoir_spec {Q : α → ℝ≥0∞} (hQ : Measurable Q) (a : α) (xs : List α) :
    Triple (reservoirWithInvariant Q a xs) (((a :: xs).map Q).sum / (a :: xs).length) Q
      estack⟨⟩ := by
  unfold reservoirWithInvariant
  vcgen [uniformInterval_spec]
-- ANCHOR_END: reservoir_spec
  case vc1 =>
    -- The invariant holds at the start of the loop.
    have h : ForIn.toList xs = xs := by simp
    simp [h, add_comm]
  case vc2 =>
    -- At the end of the loop, the invariant is at most the value of the element kept.
    simpa using ENNReal.div_le_of_le_mul' le_rfl
  case vc6 =>
    -- The invariant is preserved by a round.
    refine (invariant_le _ _ _ _ _).trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp only [binderNameHint, mPure_def, Measure.wp_eq_lintegral] <;>
      symm <;>
      refine (lintegral_dirac' _ (measurable_fun_forInStep ?_ ?_)).trans rfl <;>
      fun_prop
  -- The other goals ask that the functions involved are measurable.
  all_goals first
    | exact hQ
    | fun_prop
    | rdo_measurable
    | exact measurable_fun_forInStep (by fun_prop) (by fun_prop)

end Reservoir

open Reservoir

-- ANCHOR: reservoir_eq_sum_dirac
/-- **Reservoir sampling is uniform**: each element of the stream has the same probability. -/
theorem reservoir_eq_sum_dirac {α : Type} [MeasurableSpace α] (a : α) (xs : List α) :
    reservoir (m := Measure) a xs =
      ((a :: xs).length : ℝ≥0∞)⁻¹ • ((a :: xs).map Measure.dirac).sum := by
-- ANCHOR_END: reservoir_eq_sum_dirac
  set ν : Measure α := ((a :: xs).length : ℝ≥0∞)⁻¹ • ((a :: xs).map Measure.dirac).sum with hν
  have happly {s : Set α} (hs : MeasurableSet s) :
      ν s = ((a :: xs).map (s.indicator 1)).sum / (a :: xs).length := by
    have h (ys : List α) : (ys.map Measure.dirac).sum s = (ys.map (s.indicator 1)).sum := by
      induction ys with
      | nil => simp
      | cons y ys ih => simp [ih, Measure.dirac_apply' _ hs]
    rw [hν, smul_apply, h, smul_eq_mul, ENNReal.div_eq_inv_mul]
  -- The specification, for the indicator of `s`: `s` has at least the probability that we want.
  have hle : ν ≤ reservoir a xs := by
    refine Measure.le_iff.2 fun s hs ↦ ?_
    have h := (reservoir_spec (measurable_one.indicator hs) a xs).le_wp
    rwa [reservoirWithInvariant_eq, Measure.wp_indicator _ hs, ← happly hs] at h
  -- Both measures have mass `1`, so they are equal.
  have hν1 : ν Set.univ = 1 := by
    have h : ((a :: xs).map (Set.univ.indicator (1 : α → ℝ≥0∞))).sum = (a :: xs).length := by
      simp [Set.indicator_univ, Pi.one_def, add_comm]
    rw [happly .univ, h, ENNReal.div_self (by simp) (by simp)]
  have : IsFiniteMeasure ν := ⟨by simp [hν1]⟩
  have hle1 : reservoir (m := Measure) a xs Set.univ ≤ 1 := by rdo_subprob
  have : IsFiniteMeasure (reservoir (m := Measure) a xs) := ⟨hle1.trans_lt ENNReal.one_lt_top⟩
  exact (Measure.eq_of_le_of_measure_univ_eq hle (le_antisymm (hle _) (by rwa [hν1]))).symm
