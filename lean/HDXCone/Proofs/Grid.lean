-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HDXCone.Defs
public import HDXCone.Proofs.LogWeights
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The error bound in the original extended coordinate and its feasibility consequences. -/
open Real Set MeasureTheory Finset
open scoped ENNReal
noncomputable section

namespace HDXCone
open LogGrid

public theorem lemma_2_1_constants_proof :
    IsGreatest ((fun u : ℝ => |u * deriv (fun v : ℝ => 1 - Real.exp (-v)) u|) '' Set.Ioi 0)
        (Real.exp (-1)) ∧
      IsGreatest ((fun u : ℝ => |u * (1 - u) * Real.exp (-u)|) '' Set.Ioi 0) C₂ ∧
      C₂ < Real.exp (-1) := by
  have hd : deriv (fun v : ℝ => 1 - exp (-v)) = fun u => exp (-u) := by
    funext u
    simpa using (((hasDerivAt_id' u).neg.exp.const_sub 1).deriv)
  rw [hd]
  exact ⟨slope_sharp, curvature_sharp, curvature_lt_slope⟩

public theorem lemma_2_1_psi_curvature_proof (κ : ℝ) (hκ : 0 < κ) :
    (∀ s : ℝ, deriv (deriv (fun s : ℝ => 1 - Real.exp (-(κ * Real.exp (-s))))) s =
        κ * Real.exp (-s) * (1 - κ * Real.exp (-s)) * Real.exp (-(κ * Real.exp (-s)))) ∧
      IsGreatest (Set.range fun s : ℝ =>
        |deriv (deriv (fun s : ℝ => 1 - Real.exp (-(κ * Real.exp (-s))))) s|) C₂ := by
  refine ⟨log_kernel_curvature κ, ?_, ?_⟩
  · obtain ⟨u, hu, he⟩ := curvature_sharp.1
    have hu' : 0 < u := hu
    refine ⟨-log (u / κ), ?_⟩
    dsimp only
    rw [log_kernel_curvature, neg_neg, exp_log (div_pos hu' hκ),
      mul_div_cancel₀ u hκ.ne']
    exact he
  · rintro _ ⟨s, rfl⟩
    dsimp only
    rw [log_kernel_curvature]
    exact curvature_upper (mul_nonneg hκ.le (exp_pos _).le)

private def reciprocal (p : ℝ≥0∞) : ℝ := p⁻¹.toReal

private lemma measurable_reciprocal : Measurable reciprocal :=
  measurable_inv.ennreal_toReal

private lemma support_map {a : ℝ} (ha : 0 < a) {μ : Measure ℝ≥0∞}
    (hs : ∀ᵐ p ∂μ, ENNReal.ofReal a ≤ p) :
    ∀ᵐ x ∂μ.map reciprocal, x ∈ Icc 0 (exp (-log a)) := by
  rw [ae_map_iff measurable_reciprocal.aemeasurable
    (p := fun x => x ∈ Icc 0 (exp (-log a))) measurableSet_Icc]
  filter_upwards [hs] with p hp
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have h := ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr ha))
    (ENNReal.inv_le_inv.mpr hp)
  rw [exp_neg, exp_log ha]
  rwa [ENNReal.toReal_inv (ENNReal.ofReal a), ENNReal.toReal_ofReal ha.le] at h

private lemma integral_reciprocal (μ : Measure ℝ≥0∞) (k : ℝ) :
    (∫ x, 1 - exp (-(k * x)) ∂μ.map reciprocal) =
      ∫ p, 1 - exp (-(k * p⁻¹.toReal)) ∂μ := by
  have hm : Measurable (fun x : ℝ => 1 - exp (-(k * x))) :=
    measurable_const.sub (measurable_const.mul measurable_id).neg.exp
  exact integral_map measurable_reciprocal.aemeasurable hm.aestronglyMeasurable


private lemma integral_kernel (μ : Measure ℝ≥0∞) (k t : ℝ) :
    (∫ x, 1 - exp (-(k * t * x)) ∂μ.map reciprocal) = ∫ p, kernel k t p ∂μ := by
  rw [integral_reciprocal]
  apply integral_congr_ae
  apply ae_of_all
  intro p
  by_cases hp : p = ∞
  · simp [hp, kernel]
  · simp [kernel, hp, ENNReal.toReal_inv, div_eq_mul_inv]

private lemma node_kernel (P₁ r k t : ℝ) (n : ℕ) (hP₁ : 0 < P₁) (hr : 0 < r)
    (g : Fin (n + 2)) :
    kernel k t (logGrid P₁ r (n + 1) g) =
      (if g.val = n + 1 then 0 else
        1 - exp (-(k * t * exp (-log (P₁ * r ^ g.val))))) := by
  by_cases h : g.val < n + 1
  · have hp : 0 < P₁ * r ^ g.val := by positivity
    simp only [logGrid, ite_eq_left h, kernel, ite_eq_right ENNReal.ofReal_ne_top,
      ite_eq_right h.ne, ENNReal.toReal_ofReal hp.le, exp_neg (log _), exp_log hp,
      div_eq_mul_inv]
  · have he : g.val = n + 1 := by omega
    simp [logGrid, he, kernel]

public theorem lemma_2_1_projection_proof (P₁ r : ℝ) (G : ℕ) (hP₁ : 0 < P₁) (hr : 1 < r) (hG : 2 ≤ G) :
    ∃ proj : Measure ℝ≥0∞ → (Fin (G + 1) → ℝ),
      ∀ μ : Measure ℝ≥0∞, IsProtectionMeasure P₁ μ →
        proj μ ∈ stdSimplex ℝ (Fin (G + 1)) ∧
        ∀ k t : ℝ, 0 < k → 0 < t →
          |∫ P, kernel k t P ∂μ - ∑ g, proj μ g * kernel k t (logGrid P₁ r G g)| ≤
            max (epsInt r) (epsTail P₁ r G k t) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show G ≠ 0 by omega)
  have hr' := lt_trans zero_lt_one hr
  let s := fun j : ℕ => log (P₁ * r ^ j)
  have hgap (j : ℕ) (_ : j < n) : s j < s (j + 1) ∧ s (j + 1) - s j ≤ log r := by
    have he : s (j + 1) = s j + log r := by
      dsimp [s]
      rw [pow_succ, ← mul_assoc, log_mul (by positivity) hr'.ne']
    rw [he, add_sub_cancel_left]
    exact ⟨lt_add_of_pos_right _ (log_pos hr), le_rfl⟩
  obtain ⟨w, hw⟩ := projection hgap
  refine ⟨fun μ g => w (μ.map reciprocal) g.val, ?_⟩
  intro μ hμ
  have hm : ∀ᵐ p ∂μ, ENNReal.ofReal P₁ ≤ p := by
    rw [ae_iff]
    simp only [not_le]
    exact hμ.2
  have hp := hμ.1
  have hx : ∀ᵐ x ∂μ.map reciprocal, x ∈ Set.Icc 0 (exp (-s 0)) := by
    simpa [s] using support_map hP₁ hm
  obtain ⟨hpos, hsum, he⟩ := hw (μ.map reciprocal) inferInstance hx
  refine ⟨⟨fun i => hpos i.val (mem_range.mpr i.isLt), ?_⟩, ?_⟩
  · exact (Fin.sum_univ_eq_sum_range (w (μ.map reciprocal)) (n + 2)).trans hsum
  · intro k t hk ht
    have hem := he (k * t) (mul_pos hk ht).le
    rw [integral_kernel, Finset.sum_range, show s n = log (P₁ * r ^ n) from rfl,
      exp_neg (log _), exp_log (by positivity), ← div_eq_mul_inv] at hem
    simp only [node_kernel P₁ r k t n hP₁ hr']
    exact hem

private lemma dataset_error {R Pep Row : Type*} {P₁ r : ℝ} {G : ℕ}
    {proj : Measure ℝ≥0∞ → Fin (G + 1) → ℝ}
    (hproj : ∀ μ, IsProtectionMeasure P₁ μ → ∀ k t : ℝ, 0 < k → 0 < t →
      |∫ P, kernel k t P ∂μ - ∑ g, proj μ g * kernel k t (logGrid P₁ r G g)| ≤
        max (epsInt r) (epsTail P₁ r G k t))
    (D : Dataset R Pep Row) (μ : R → Measure ℝ≥0∞)
    (hμ : ∀ i, IsProtectionMeasure P₁ (μ i)) (hk : ∀ i, 0 < D.kint i)
    (ht : ∀ ρ, 0 < D.time ρ) (ρ : Row) :
    |D.trueUptake μ ρ - D.gridUptake (logGrid P₁ r G) (fun i => proj (μ i)) ρ| ≤
      D.outerSlack P₁ r G ρ := by
  unfold Dataset.trueUptake Dataset.gridUptake Dataset.outerSlack
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i _ => hproj _ (hμ i) _ _ (hk i) (ht ρ))

public theorem lemma_2_1_outer_bound_proof (P₁ r : ℝ) (G : ℕ) (hP₁ : 0 < P₁) (hr : 1 < r) (hG : 2 ≤ G) :
    ∃ proj : Measure ℝ≥0∞ → (Fin (G + 1) → ℝ),
      (∀ μ : Measure ℝ≥0∞, IsProtectionMeasure P₁ μ → proj μ ∈ stdSimplex ℝ (Fin (G + 1))) ∧
      ∀ {R Pep Row : Type} (D : Dataset R Pep Row) (μ : R → Measure ℝ≥0∞),
        (∀ i, IsProtectionMeasure P₁ (μ i)) → (∀ i, 0 < D.kint i) → (∀ ρ, 0 < D.time ρ) →
        ∀ ρ, |D.trueUptake μ ρ - D.gridUptake (logGrid P₁ r G) (fun i => proj (μ i)) ρ| ≤
          D.outerSlack P₁ r G ρ := by
  obtain ⟨proj, h⟩ := lemma_2_1_projection_proof P₁ r G hP₁ hr hG
  refine ⟨proj, fun μ hμ => (h μ hμ).1, ?_⟩
  intro R Pep Row D μ hμ hk ht
  exact dataset_error (proj := proj) (fun ν hν => (h ν hν).2) D μ hμ hk ht

section
variable {R Pep Row : Type*}

public theorem theorem_1A_outer_proof [Fintype R] (D : Dataset R Pep Row) (P₁ r : ℝ) (G : ℕ) (hP₁ : 0 < P₁)
    (hr : 1 < r) (hG : 2 ≤ G) (hk : ∀ i, 0 < D.kint i) (ht : ∀ ρ, 0 < D.time ρ)
    (βmin βmax : Pep → ℝ) (z : ℝ) :
    ∃ proj : Measure ℝ≥0∞ → (Fin (G + 1) → ℝ),
      ∀ (μ : R → Measure ℝ≥0∞) (β : Pep → ℝ), (∀ i, IsProtectionMeasure P₁ (μ i)) →
        (∀ p, β p ∈ Set.Icc (βmin p) (βmax p)) →
        (∀ ρ, |β (D.pep ρ) * D.obs ρ - D.trueUptake μ ρ| ≤ z * β (D.pep ρ) * D.sig ρ) →
        ((fun i => proj (μ i)), β) ∈ D.feasSet (logGrid P₁ r G) βmin βmax z (D.outerSlack P₁ r G) := by
  obtain ⟨proj, h⟩ := lemma_2_1_projection_proof P₁ r G hP₁ hr hG
  refine ⟨proj, ?_⟩
  intro μ β hμ hb hfit
  refine ⟨⟨fun i => (h _ (hμ i)).1, hb⟩, fun ρ => ?_⟩
  have he := dataset_error (proj := proj) (fun ν hν => (h ν hν).2) D μ hμ hk ht ρ
  exact (abs_sub_le _ _ _).trans (add_le_add (hfit ρ) he)

end

section
variable {R Pep Row₀ Row₁ : Type*}

public theorem theorem_2_outer_sound_proof [Fintype R] (D₀ : Dataset R Pep Row₀) (D₁ : Dataset R Pep Row₁)
    (S : Set R) (P₁ r : ℝ) (G : ℕ) (hP₁ : 0 < P₁) (hr : 1 < r) (hG : 2 ≤ G)
    (hk₀ : ∀ i, 0 < D₀.kint i) (hk₁ : ∀ i, 0 < D₁.kint i) (ht₀ : ∀ ρ, 0 < D₀.time ρ)
    (ht₁ : ∀ ρ, 0 < D₁.time ρ) (βmin βmax : ℝ) (δLC : Option ℝ) (z : ℝ) :
    localNullGrid D₀ D₁ S (logGrid P₁ r G) βmin βmax δLC z (D₀.outerSlack P₁ r G)
        (D₁.outerSlack P₁ r G) = ∅ →
      ¬ localNullContinuous D₀ D₁ S P₁ βmin βmax δLC z := by
  rintro hempty ⟨μ₀, μ₁, β₀, β₁, h₀, h₁, heq, hb₀, hb₁, hc, hf₀, hf₁⟩
  obtain ⟨proj, h⟩ := lemma_2_1_projection_proof P₁ r G hP₁ hr hG
  apply Set.notMem_empty (fun i => proj (μ₀ i), fun i => proj (μ₁ i), β₀, β₁)
  rw [← hempty]
  refine ⟨fun i => (h _ (h₀ i)).1, fun i => (h _ (h₁ i)).1,
    fun i hi => congrArg proj (heq i hi), hb₀, hb₁, hc, ?_, ?_⟩
  · intro ρ
    have he := dataset_error (proj := proj) (fun ν hν => (h ν hν).2) D₀ μ₀ h₀ hk₀ ht₀ ρ
    exact (abs_sub_le _ _ _).trans (add_le_add (hf₀ ρ) he)
  · intro ρ
    have he := dataset_error (proj := proj) (fun ν hν => (h ν hν).2) D₁ μ₁ h₁ hk₁ ht₁ ρ
    exact (abs_sub_le _ _ _).trans (add_le_add (hf₁ ρ) he)

end
end HDXCone
