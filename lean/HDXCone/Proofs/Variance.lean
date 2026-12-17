-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HDXCone.Defs
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The variance identity and the population envelope bound. -/
open MeasureTheory ProbabilityTheory Finset
namespace HDXCone

public theorem theorem_3_identity_proof {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (q : ι → ℝ) :
    ∑ i ∈ s, q i * (1 - q i) =
        (∑ i ∈ s, q i) * (1 - (∑ i ∈ s, q i) / s.card) -
          ∑ i ∈ s, (q i - (∑ j ∈ s, q j) / s.card) ^ 2 ∧
      ∑ i ∈ s, q i * (1 - q i) ≤ (∑ i ∈ s, q i) * (1 - (∑ i ∈ s, q i) / s.card) ∧
      (∑ i ∈ s, q i * (1 - q i) = (∑ i ∈ s, q i) * (1 - (∑ i ∈ s, q i) / s.card) ↔
        ∀ i ∈ s, q i = (∑ j ∈ s, q j) / s.card) := by
  let m := (∑ i ∈ s, q i) / s.card
  have hn : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hs).ne'
  have hm : (s.card : ℝ) * m = ∑ i ∈ s, q i := mul_div_cancel₀ _ hn
  have h₁ : ∑ i ∈ s, q i * (1 - q i) =
      (∑ i ∈ s, q i) * (1 - m) - ∑ i ∈ s, (q i - m) ^ 2 := by
    simp only [mul_sub, mul_one, sub_sq, sum_sub_distrib, sum_add_distrib, sum_const,
      nsmul_eq_mul, ← sum_mul, ← mul_sum, ← sq]
    linarith only [congrArg (· * m) hm]
  have hp (i : ι) (_ : i ∈ s) := sq_nonneg (q i - m)
  refine ⟨h₁, h₁.le.trans (sub_le_self _ (sum_nonneg hp)), ?_⟩
  rw [h₁, sub_eq_self, sum_eq_zero_iff_of_nonneg hp]
  simp only [sq_eq_zero_iff, sub_eq_zero, m]

private lemma binary_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hm : Measurable Y)
    (h : ∀ᵐ ω ∂P, Y ω = 0 ∨ Y ω = 1) : MemLp Y 2 P := by
  refine MemLp.of_bound hm.aestronglyMeasurable 1 ?_
  filter_upwards [h] with ω hω
  rcases hω with hω | hω <;> simp [hω]

public theorem theorem_3_variance_proof {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (s : Finset ι) (hs : s.Nonempty) (Y : ι → Ω → ℝ) (q : ι → ℝ)
    (hYm : ∀ i, Measurable (Y i)) (hY01 : ∀ i, ∀ᵐ ω ∂P, Y i ω = 0 ∨ Y i ω = 1)
    (hq : ∀ i, ∫ ω, Y i ω ∂P = q i) (hind : iIndepFun Y P) :
    variance (fun ω => ∑ i ∈ s, Y i ω) P = ∑ i ∈ s, q i * (1 - q i) ∧
      variance (fun ω => ∑ i ∈ s, Y i ω) P ≤ (∑ i ∈ s, q i) * (1 - (∑ i ∈ s, q i) / s.card) := by
  have hm (i : ι) := binary_memLp (hYm i) (hY01 i)
  have he (i : ι) : variance (Y i) P = q i * (1 - q i) := by
    have hsquare : Y i ^ 2 =ᵐ[P] Y i := by
      filter_upwards [hY01 i] with ω hω
      rcases hω with hω | hω <;> simp [hω]
    rw [variance_eq_sub (hm i), integral_congr_ae hsquare, hq]
    ring
  have hsum := IndepFun.variance_sum (s := s) (fun i _ => hm i)
    (fun _ _ _ _ hij => hind.indepFun hij)
  rw [show (fun ω => ∑ i ∈ s, Y i ω) = ∑ i ∈ s, Y i from
    funext fun ω => (sum_apply ω s Y).symm, hsum]
  simp only [he]
  exact ⟨trivial, (theorem_3_identity_proof s hs q).2.1⟩

public theorem theorem_3_envelope_proof {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (s : Finset ι) (hs : s.Nonempty) (Y : ι → Ω → ℝ) (q : ι → ℝ)
    (hYm : ∀ i, Measurable (Y i)) (hY01 : ∀ i, ∀ᵐ ω ∂P, Y i ω = 0 ∨ Y i ω = 1)
    (hq : ∀ i, ∫ ω, Y i ω ∂P = q i) (hind : iIndepFun Y P) (B₀ Bt : Ω → ℝ) (Δm : ℝ)
    (hΔm : Δm ≠ 0) (hB₀ : MemLp B₀ 2 P) (hBt : MemLp Bt 2 P)
    (hvar : variance Bt P = variance B₀ P)
    (hcov : covariance Bt (fun ω => ∑ i ∈ s, Y i ω) P = 0)
    (hmean : ∫ ω, Bt ω ∂P = ∫ ω, B₀ ω ∂P) :
    (∫ ω, (Bt ω + Δm * ∑ i ∈ s, Y i ω) ∂P - ∫ ω, B₀ ω ∂P) / Δm = ∑ i ∈ s, q i ∧
      (variance (fun ω => Bt ω + Δm * ∑ i ∈ s, Y i ω) P - variance B₀ P) / Δm ^ 2 ≤
        ((∫ ω, (Bt ω + Δm * ∑ i ∈ s, Y i ω) ∂P - ∫ ω, B₀ ω ∂P) / Δm) *
          (1 - ((∫ ω, (Bt ω + Δm * ∑ i ∈ s, Y i ω) ∂P - ∫ ω, B₀ ω ∂P) / Δm) / s.card) := by
  have hm (i : ι) := binary_memLp (hYm i) (hY01 i)
  -- Only the supplied mean and variance of the baseline enter the subtraction.
  have _hbase := hB₀.integrable (by simp)
  have hsum := memLp_finsetSum s (fun i _ => hm i)
  have hi := (hsum.const_mul Δm).integrable (by simp)
  have he : (∫ ω, (Bt ω + Δm * ∑ i ∈ s, Y i ω) ∂P - ∫ ω, B₀ ω ∂P) / Δm = ∑ i ∈ s, q i := by
    rw [integral_add (hBt.integrable (by simp)) hi, integral_const_mul,
      integral_finsetSum s (fun i _ => (hm i).integrable (by simp)), hmean]
    simp only [hq]
    field_simp
    ring
  refine ⟨he, ?_⟩
  rw [he, variance_fun_add hBt (hsum.const_mul Δm), covariance_const_mul_right, hcov,
    variance_const_mul, hvar, mul_zero, mul_zero, add_zero, add_sub_cancel_left,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 hΔm)]
  exact (theorem_3_variance_proof P s hs Y q hYm hY01 hq hind).2

end HDXCone
