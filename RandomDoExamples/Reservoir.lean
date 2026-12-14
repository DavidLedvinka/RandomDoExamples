/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import RandomDoExamples.ForRandomDo

/-!
# Reservoir sampling

Reservoir sampling draws an element uniformly from a stream whose length is not known in advance,
keeping a single element in memory: the `n`-th element replaces the one kept with probability
`1 / n`.

## Main definitions

* `reservoir`: the program.

## Main statements

* `reservoir_eq_sum_dirac`: each element of the stream is returned with the same probability.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Distributions
open scoped ENNReal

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

lemma measurable_step (x : α) : Measurable (step x) := by
  have : Measurable fun s : α × ℕ ↦ (rdo
      let i ← uniformInterval (m := Measure) 0 (s.2 + 1)
      if i = 0 then return .yield (x, s.2 + 1) else return .yield (s.1, s.2 + 1) :
        Measure (ForInStep (α × ℕ))) := by
    rdo_measurable
  exact this

lemma lintegral_step (x : α) (s : α × ℕ) {g : ForInStep (α × ℕ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ t, g t ∂step x s = ((s.2 : ℝ≥0∞) + 1)⁻¹ *
      (g (.yield (x, s.2 + 1)) + s.2 * g (.yield (s.1, s.2 + 1))) := by
  rw [step, Measure.lintegral_bind (Measurable.of_discrete).aemeasurable hg.aemeasurable,
    lintegral_uniformInterval, Nat.cast_add, Nat.cast_one, Finset.sum_range_succ',
    add_comm (∑ _ ∈ _, _)]
  simp [lintegral_dirac' _ hg]

lemma measurable_mForIn_step (xs : List α) :
    Measurable fun s : α × ℕ ↦ mForIn (m := Measure) xs s step := by
  refine measurable_id.forInList (f := fun _ ↦ step)
    (fun x _ ↦ (measurable_step x).comp measurable_snd) fun x _ _ s ↦ ?_
  rw [← lintegral_one, lintegral_step x s measurable_const]
  finiteness

/-- The invariant of the loop: after `n` elements, and then those of `xs`, the element `kept` still
counts for `n` elements. -/
lemma lintegral_mForIn_step {Q : α → ℝ≥0∞} (hQ : Measurable Q) (xs : List α) (kept : α) {n : ℕ}
    (hn : n ≠ 0) :
    ∫⁻ s, Q s.1 ∂mForIn (m := Measure) xs (kept, n) step =
      ((n : ℝ≥0∞) + xs.length)⁻¹ * (n * Q kept + (xs.map Q).sum) := by
  induction xs generalizing kept n with
  | nil =>
    simp only [List.mForIn_nil, mPure_def]
    rw [lintegral_dirac' _ (by fun_prop)]
    simp [← mul_assoc, ENNReal.inv_mul_cancel, hn]
  | cons x xs ih =>
    have hloop := measurable_mForIn_step xs
    rw [List.mForIn_cons, mBind_def, Measure.lintegral_bind
      (measurable_fun_forInStep (by fun_prop) hloop).aemeasurable (by fun_prop),
      lintegral_step x _ ?hm]
    case hm =>
      have hint : Measurable fun μ : Measure (α × ℕ) ↦ ∫⁻ s, Q s.1 ∂μ :=
        Measure.measurable_lintegral (by fun_prop)
      exact measurable_fun_forInStep (hint.comp (by fun_prop)) (hint.comp hloop)
    simp only [ih x n.succ_ne_zero, ih kept n.succ_ne_zero, Nat.succ_eq_add_one, List.length_cons,
      List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
    set S := (xs.map Q).sum
    have hN : (n : ℝ≥0∞) + (xs.length + 1) = n + 1 + xs.length := by ring
    calc _ = ((n : ℝ≥0∞) + 1)⁻¹ * (n + 1) *
          ((n + 1 + xs.length : ℝ≥0∞)⁻¹ * (n * Q kept + (Q x + S))) := by ring
      _ = _ := by rw [ENNReal.inv_mul_cancel (by simp) (by finiteness), one_mul, hN]

end Reservoir

open Reservoir

-- ANCHOR: reservoir_eq_sum_dirac
/-- **Reservoir sampling is uniform**: each element of the stream has the same probability. -/
theorem reservoir_eq_sum_dirac {α : Type} [MeasurableSpace α] (a : α) (xs : List α) :
    reservoir (m := Measure) a xs =
      ((a :: xs).length : ℝ≥0∞)⁻¹ • ((a :: xs).map Measure.dirac).sum := by
-- ANCHOR_END: reservoir_eq_sum_dirac
  refine Measure.ext_of_lintegral _ fun Q hQ ↦ ?_
  have hsum (ys : List α) : ∫⁻ x, Q x ∂(ys.map Measure.dirac).sum = (ys.map Q).sum := by
    induction ys with
    | nil => simp
    | cons y ys ih => simp [lintegral_add_measure, lintegral_dirac' _ hQ, ih]
  simp only [reservoir_eq_mForIn, mBind_def, mPure_def]
  rw [Measure.lintegral_bind (by fun_prop) hQ.aemeasurable, lintegral_smul_measure, hsum]
  simp_rw [lintegral_dirac' _ hQ]
  rw [lintegral_mForIn_step hQ xs a one_ne_zero]
  simp [add_comm]
