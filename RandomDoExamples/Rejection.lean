/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import RandomDo

/-!
# Rejection sampling

`rejection draw accept` draws from `draw` until `accept` holds, and returns the accepted value.
On `Measure`, it is the measure `draw` conditioned on the set of accepted values.

## Main definitions

* `rejection`: the rejection sampling program.

## Main statements

* `rejection_eq_cond`: rejection sampling is conditioning.
* `MeasureTheory.Measure.loop_eq_smul`: the law of a loop whose body exits with a measure `D`, or
  goes back to its starting state with probability `r`, is `(1 - r)⁻¹ • D`.
* `MeasureTheory.Measure.loop_reject`: the same for a body that draws from a probability measure and
  accepts or rejects the value drawn.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory.Measure

variable {σ Ω : Type*} [MeasurableSpace σ] [MeasurableSpace Ω]

/-- A loop whose body exits with a measure `D`, or goes back to its starting state `b` with
probability `r`, exits with the measure `(1 - r)⁻¹ • D`. -/
theorem loop_eq_smul {f : σ → Measure (ForInStep σ)} (hf : Measurable f) {b : σ} {D : Measure σ}
    {r : ℝ≥0∞} (h : f b = D.map ForInStep.done + r • dirac (ForInStep.yield b)) :
    loop f b = (1 - r)⁻¹ • D := by
  have hlint {Q : ForInStep σ → ℝ≥0∞} (hQ : Measurable Q) :
      ∫⁻ t, Q t ∂f b = ∫⁻ a, Q (.done a) ∂D + r * Q (.yield b) := by
    rw [h, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac' _ hQ,
      lintegral_map hQ measurable_forInStep_done, smul_eq_mul]
  have hexit (n : ℕ) : loopExit f n b = r ^ n • D := by
    refine ext_of_lintegral _ fun Q hQ ↦ ?_
    induction n with
    | zero =>
      rw [lintegral_loopExit_zero f b hQ, hlint (hQ.forInStepElim measurable_zero)]
      simp
    | succ n ih =>
      have hm : Measurable (ForInStep.elim 0 fun a ↦ ∫⁻ x, Q x ∂loopExit f n a) :=
        measurable_zero.forInStepElim ((measurable_lintegral hQ).comp (measurable_loopExit hf n))
      rw [lintegral_loopExit_succ hf n b hQ, hlint hm]
      simp [ih, pow_succ', mul_assoc]
  ext s hs
  simp [loop, Measure.sum_apply _ hs, hexit, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]

-- ANCHOR: loop_reject
/-- A loop that draws from a probability measure `ρ` until the value drawn satisfies `p` exits with
the measure `ρ` conditioned on `p`. -/
theorem loop_reject (ρ : Measure Ω) [IsProbabilityMeasure ρ] {p : Ω → Prop} [DecidablePred p]
    (hp : MeasurableSet {x | p x}) {h : Ω → σ} (hh : Measurable h) (b : σ) :
    loop (fun _ ↦ ρ.bind fun x ↦
      if p x then dirac (ForInStep.done (h x)) else dirac (ForInStep.yield b)) b =
      (ρ[|{x | p x}]).map h := by
-- ANCHOR_END: loop_reject
  have hbody : Measurable fun x ↦
      if p x then dirac (ForInStep.done (h x)) else dirac (ForInStep.yield b) :=
    .ite hp (by fun_prop) (by fun_prop)
  rw [loop_eq_smul (D := (ρ.restrict {x | p x}).map h) (r := ρ {x | p x}ᶜ) measurable_const,
    ProbabilityTheory.cond, Measure.map_smul _ hh.aemeasurable, ← prob_compl_eq_one_sub hp.compl,
    compl_compl]
  refine ext_of_lintegral _ fun Q hQ ↦ ?_
  rw [lintegral_bind hbody.aemeasurable hQ.aemeasurable, ← lintegral_add_compl _ hp,
    lintegral_add_measure, map_map measurable_forInStep_done hh,
    lintegral_map hQ (measurable_forInStep_done.comp hh), lintegral_smul_measure,
    lintegral_dirac' _ hQ]
  congr 1
  · refine setLIntegral_congr_fun hp fun x (hx : p x) ↦ ?_
    simp [hx, lintegral_dirac' _ hQ]
  · rw [setLIntegral_congr_fun (g := fun _ ↦ Q (.yield b)) hp.compl fun x (hx : ¬ p x) ↦ ?_]
    · simp [mul_comm]
    · simp [hx, lintegral_dirac' _ hQ]

end MeasureTheory.Measure

section Program

variable {m : (α : Type) → [MeasurableSpace α] → Type} [MeasurableSpaceMonad m]
  {α : Type} [MeasurableSpace α]

-- ANCHOR: rejection
/-- Draw from `draw` until `accept` holds, and return the accepted value. -/
def rejection [MeasurableSpaceLoop m] [Inhabited α] (draw : m α) (accept : α → Bool) : m α := rdo
  repeat rdo
    let x ← draw
    if accept x then return x
-- ANCHOR_END: rejection

end Program

-- ANCHOR: rejection_eq_cond
/-- **Rejection sampling is conditioning**: on `Measure`, the program returns `μ` conditioned on the
set of accepted values. -/
theorem rejection_eq_cond {α : Type} [MeasurableSpace α] [Inhabited α] (μ : Measure α)
    [IsProbabilityMeasure μ] {accept : α → Bool} (h : Measurable accept) :
    rejection μ accept = μ[|{x | accept x}] := by
  unfold rejection
  dsimp only [mBind_def, mPure_def, Measure.mForIn_eq_loop]
  rw [Measure.loop_reject μ (p := fun x ↦ accept x = true) (h := fun x ↦ (some x, ()))
    (h (measurableSet_singleton true)) (by fun_prop), Measure.bind_map (by fun_prop) (by fun_prop)]
  simp [Break.runK, Measure.bind_dirac]
-- ANCHOR_END: rejection_eq_cond
