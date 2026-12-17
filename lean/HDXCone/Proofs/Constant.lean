-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HDXCone.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Certified decimal enclosure of the curvature constant.
We bound the exponential at one fourth of the argument and then raise to
the fourth power. The degree-eleven Taylor sums use exact rational arithmetic. -/

open Real
namespace HDXCone

set_option maxHeartbeats 800000 in
private lemma exp_lower : 0.5196974325 ≤ exp (-0.6545084972) := by
  have h := (abs_le.mp (Real.exp_bound (x := -0.6545084972) (n := 12)
    (by norm_num) (by norm_num))).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith only [h]

set_option maxHeartbeats 800000 in
private lemma exp_upper : exp (-0.6545084971) ≤ 0.5196974327 := by
  have h := (abs_le.mp (Real.exp_bound (x := -0.6545084971) (n := 12)
    (by norm_num) (by norm_num))).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith only [h]

public theorem lemma_2_1_C2_value_proof : |C₂ - 0.30900479| < 5e-9 := by
  have h₁ : (2.23606797749 : ℝ) < √5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h₂ : √5 < (2.23606797750 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  let x : ℝ := -((3 + √5) / 8)
  have hx₁ : 0.5196974325 ≤ exp x :=
    exp_lower.trans (exp_le_exp.mpr (by unfold x; linarith))
  have hx₂ : exp x ≤ 0.5196974327 :=
    (exp_le_exp.mpr (by unfold x; linarith)).trans exp_upper
  have he : C₂ = (2 + √5) * exp x ^ 4 := by
    rw [C₂, ← Real.exp_nat_mul]
    congr 2
    unfold x
    norm_num
    ring
  have hl := mul_le_mul (add_le_add_right h₁.le 2)
    (pow_le_pow_left₀ (by norm_num) hx₁ 4) (by norm_num) (by positivity)
  have hu := mul_le_mul (add_le_add_right h₂.le 2)
    (pow_le_pow_left₀ (exp_pos x).le hx₂ 4) (by positivity) (by norm_num)
  rw [he, abs_lt]
  constructor <;> linarith only [hl, hu]

end HDXCone
