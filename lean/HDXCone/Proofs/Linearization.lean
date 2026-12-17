-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HDXCone.Defs
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.Order.Compact

/-!
# Proofs: Theorems 1A, 1B, 1C and the Theorem 2 polytope / baseline rows

Each `X_proof` restates the row `X` of the paper statements file verbatim and proves it.
-/

@[expose] public section

set_option linter.deprecated false

open MeasureTheory
open scoped ENNReal

namespace HDXCone

namespace LinAux

variable {R Pep Row Gt : Type*} [Fintype Gt]

/-! ### Auxiliary lemmas -/

lemma gridUptake_comb (D : Dataset R Pep Row) (node : Gt → ℝ≥0∞) (a b : ℝ)
    (w w' : R → Gt → ℝ) (ρ : Row) :
    D.gridUptake node (a • w + b • w') ρ =
      a * D.gridUptake node w ρ + b * D.gridUptake node w' ρ := by
  simp only [Dataset.gridUptake, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

lemma continuous_gridUptake (D : Dataset R Pep Row) (node : Gt → ℝ≥0∞) (ρ : Row) :
    Continuous (fun w : R → Gt → ℝ => D.gridUptake node w ρ) := by
  unfold Dataset.gridUptake
  exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun g _ => by fun_prop

lemma scaledResid_comb (D : Dataset R Pep Row) (node : Gt → ℝ≥0∞) (a b : ℝ)
    (x y : (R → Gt → ℝ) × (Pep → ℝ)) (ρ : Row) :
    D.scaledResid node (a • x + b • y).2 (a • x + b • y).1 ρ =
      a * D.scaledResid node x.2 x.1 ρ + b * D.scaledResid node y.2 y.1 ρ := by
  have e : D.gridUptake node (a • x + b • y).1 ρ =
      a * D.gridUptake node x.1 ρ + b * D.gridUptake node y.1 ρ :=
    gridUptake_comb D node a b x.1 y.1 ρ
  simp only [Dataset.scaledResid, e]
  simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma continuous_scaledResid (D : Dataset R Pep Row) (node : Gt → ℝ≥0∞) (ρ : Row) :
    Continuous (fun x : (R → Gt → ℝ) × (Pep → ℝ) => D.scaledResid node x.2 x.1 ρ) := by
  have h := continuous_gridUptake D node ρ
  unfold Dataset.scaledResid
  fun_prop

lemma abs_comb_le {a b u v U V : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : |u| ≤ U) (hv : |v| ≤ V) :
    |a * u + b * v| ≤ a * U + b * V := by
  calc |a * u + b * v| ≤ |a * u| + |b * v| := abs_add_le _ _
    _ = a * |u| + b * |v| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * U + b * V :=
      add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)

lemma resid_comb_le {a b β β' o A A' z s d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h : |β * o - A| ≤ z * β * s + d) (h' : |β' * o - A'| ≤ z * β' * s + d) :
    |(a * β + b * β') * o - (a * A + b * A')| ≤ z * (a * β + b * β') * s + d := by
  have key := abs_comb_le ha hb h h'
  have e1 : (a * β + b * β') * o - (a * A + b * A') = a * (β * o - A) + b * (β' * o - A') := by
    ring
  have e2 : z * (a * β + b * β') * s + d = a * (z * β * s + d) + b * (z * β' * s + d) := by
    linear_combination (-d) * hab
  rw [e1, e2]
  exact key

lemma convex_domain (βmin βmax : Pep → ℝ) :
    Convex ℝ (Dataset.domain βmin βmax : Set ((R → Gt → ℝ) × (Pep → ℝ))) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, fun p => ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply]
    exact convex_stdSimplex ℝ Gt (hx.1 i) (hy.1 i) ha hb hab
  · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply]
    exact convex_Icc (βmin p) (βmax p) (hx.2 p) (hy.2 p) ha hb hab

lemma domain_eq (βmin βmax : Pep → ℝ) :
    (Dataset.domain βmin βmax : Set ((R → Gt → ℝ) × (Pep → ℝ))) =
      (Set.univ.pi fun _ : R => stdSimplex ℝ Gt) ×ˢ
        Set.univ.pi fun p => Set.Icc (βmin p) (βmax p) := by
  ext x
  simp only [Dataset.domain, Set.mem_setOf_eq, Set.mem_prod, Set.mem_univ_pi]

lemma isCompact_domain (βmin βmax : Pep → ℝ) :
    IsCompact (Dataset.domain βmin βmax : Set ((R → Gt → ℝ) × (Pep → ℝ))) := by
  rw [domain_eq]
  exact (isCompact_univ_pi fun _ => isCompact_stdSimplex ℝ Gt).prod
    (isCompact_univ_pi fun _ => isCompact_Icc)

lemma isClosed_feasSet (D : Dataset R Pep Row) (node : Gt → ℝ≥0∞) (βmin βmax : Pep → ℝ)
    (z : ℝ) (δ : Row → ℝ) : IsClosed (D.feasSet node βmin βmax z δ) := by
  have e : D.feasSet node βmin βmax z δ = Dataset.domain βmin βmax ∩
      ⋂ ρ, {x : (R → Gt → ℝ) × (Pep → ℝ) |
        |x.2 (D.pep ρ) * D.obs ρ - D.gridUptake node x.1 ρ| ≤
          z * x.2 (D.pep ρ) * D.sig ρ + δ ρ} := by
    ext x
    simp only [Dataset.feasSet, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
  rw [e]
  refine (isCompact_domain βmin βmax).isClosed.inter
    (isClosed_iInter fun ρ => isClosed_le ?_ ?_)
  · have h := continuous_gridUptake D node ρ
    fun_prop
  · fun_prop

/-- Minkowski's inequality for the Euclidean norm of a finite family. -/
lemma sqrt_sum_sq_add_le {ι : Type*} (s : Finset ι) (u v : ι → ℝ) :
    Real.sqrt (∑ i ∈ s, (u i + v i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, u i ^ 2) + Real.sqrt (∑ i ∈ s, v i ^ 2) := by
  have hA : 0 ≤ Real.sqrt (∑ i ∈ s, u i ^ 2) := Real.sqrt_nonneg _
  have hB : 0 ≤ Real.sqrt (∑ i ∈ s, v i ^ 2) := Real.sqrt_nonneg _
  have hA2 : Real.sqrt (∑ i ∈ s, u i ^ 2) ^ 2 = ∑ i ∈ s, u i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hB2 : Real.sqrt (∑ i ∈ s, v i ^ 2) ^ 2 = ∑ i ∈ s, v i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hcs : ∑ i ∈ s, u i * v i ≤
      Real.sqrt (∑ i ∈ s, u i ^ 2) * Real.sqrt (∑ i ∈ s, v i ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s u v
    rw [← hA2, ← hB2, ← mul_pow] at h
    exact (abs_le_of_sq_le_sq' h (mul_nonneg hA hB)).2
  rw [Real.sqrt_le_left (add_nonneg hA hB)]
  have expand : ∑ i ∈ s, (u i + v i) ^ 2 =
      ∑ i ∈ s, u i ^ 2 + 2 * ∑ i ∈ s, u i * v i + ∑ i ∈ s, v i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [expand]
  nlinarith [hcs, hA2, hB2]

lemma sqrt_sum_sq_smul {ι : Type*} (s : Finset ι) (a : ℝ) (ha : 0 ≤ a) (u : ι → ℝ) :
    Real.sqrt (∑ i ∈ s, (a * u i) ^ 2) = a * Real.sqrt (∑ i ∈ s, u i ^ 2) := by
  simp_rw [mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

/-- Joint convexity of the quadratic-over-linear function `(u, s) ↦ u² / s` on `s > 0`. -/
lemma qol_comb {a b u v s t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hs : 0 < s)
    (ht : 0 < t) :
    (a * u + b * v) ^ 2 / (a * s + b * t) ≤ a * (u ^ 2 / s) + b * (v ^ 2 / t) := by
  have hst : 0 < a * s + b * t := by
    rcases ha.eq_or_lt with h | h
    · rw [← h, zero_add] at hab
      rw [← h, hab]
      simpa using ht
    · have h1 := mul_pos h hs
      have h2 := mul_nonneg hb ht.le
      linarith
  obtain ⟨p, rfl⟩ : ∃ p, u = p * s := ⟨u / s, by field_simp⟩
  obtain ⟨q, rfl⟩ : ∃ q, v = q * t := ⟨v / t, by field_simp⟩
  have e1 : (p * s) ^ 2 / s = p ^ 2 * s := by field_simp
  have e2 : (q * t) ^ 2 / t = q ^ 2 * t := by field_simp
  rw [e1, e2, div_le_iff₀ hst]
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg ha hb) (mul_nonneg hs.le ht.le))
    (sq_nonneg (p - q))]

lemma sum_qol_comb {ι : Type*} (S : Finset ι) (u v : ι → ℝ) {a b s t : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) (hs : 0 < s) (ht : 0 < t) :
    (∑ i ∈ S, (a * u i + b * v i) ^ 2) / (a * s + b * t) ≤
      a * ((∑ i ∈ S, u i ^ 2) / s) + b * ((∑ i ∈ S, v i ^ 2) / t) := by
  rw [Finset.sum_div, Finset.sum_div, Finset.sum_div, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => qol_comb ha hb hab hs ht

end LinAux

/-! ### Theorem 1 -/

section Theorem1

variable {R Pep Row Gt : Type*} [Fintype Gt]

theorem theorem_1A_equiv_proof (D : Dataset R Pep Row) (node : Gt → ℝ≥0∞) (β : Pep → ℝ)
    (w : R → Gt → ℝ) (z : ℝ) (hβ : ∀ p, 0 < β p) (hσ : ∀ ρ, 0 < D.sig ρ) :
    (∀ ρ, |D.stdResid node β w ρ| ≤ z) ↔
      ∀ ρ, |β (D.pep ρ) * D.obs ρ - D.gridUptake node w ρ| ≤ z * β (D.pep ρ) * D.sig ρ := by
  refine forall_congr' fun ρ => ?_
  have hb := hβ (D.pep ρ)
  have hs := hσ ρ
  have e : D.stdResid node β w ρ =
      (β (D.pep ρ) * D.obs ρ - D.gridUptake node w ρ) / (β (D.pep ρ) * D.sig ρ) := by
    unfold Dataset.stdResid
    field_simp
  rw [e, abs_div, abs_of_pos (mul_pos hb hs), div_le_iff₀ (mul_pos hb hs), ← mul_assoc]

theorem theorem_1A_polytope_proof [Fintype R] [Fintype Pep] (D : Dataset R Pep Row)
    (node : Gt → ℝ≥0∞) (βmin βmax : Pep → ℝ) (z : ℝ) (δ : Row → ℝ) :
    Convex ℝ (D.feasSet node βmin βmax z δ) ∧ IsCompact (D.feasSet node βmin βmax z δ) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    refine ⟨LinAux.convex_domain βmin βmax hx.1 hy.1 ha hb hab, fun ρ => ?_⟩
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, LinAux.gridUptake_comb]
    exact LinAux.resid_comb_le ha hb hab (hx.2 ρ) (hy.2 ρ)
  · exact (LinAux.isCompact_domain βmin βmax).of_isClosed_subset
      (LinAux.isClosed_feasSet D node βmin βmax z δ) fun x hx => hx.1

theorem theorem_1A_mono_proof (D : Dataset R Pep Row) (node : Gt → ℝ≥0∞) (βmin βmax : Pep → ℝ)
    (δ : Row → ℝ) (hβ : ∀ p, 0 ≤ βmin p) (hσ : ∀ ρ, 0 ≤ D.sig ρ) {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    D.feasSet node βmin βmax z₁ δ ⊆ D.feasSet node βmin βmax z₂ δ := by
  intro x hx
  refine ⟨hx.1, fun ρ => (hx.2 ρ).trans ?_⟩
  have hβ0 : 0 ≤ x.2 (D.pep ρ) := (hβ _).trans (hx.1.2 _).1
  nlinarith [mul_le_mul_of_nonneg_right hz (mul_nonneg hβ0 (hσ ρ))]

theorem theorem_1A_bisection_proof (zhi tol : ℝ) (hzhi : 0 < zhi) (htol : 0 < tol) :
    zhi / 2 ^ ⌈Real.logb 2 (zhi / tol)⌉₊ ≤ tol := by
  have hq : 0 < zhi / tol := div_pos hzhi htol
  have h1 : zhi / tol ≤ (2 : ℝ) ^ ⌈Real.logb 2 (zhi / tol)⌉₊ := by
    calc zhi / tol = (2 : ℝ) ^ Real.logb 2 (zhi / tol) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hq).symm
      _ ≤ (2 : ℝ) ^ (⌈Real.logb 2 (zhi / tol)⌉₊ : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = (2 : ℝ) ^ ⌈Real.logb 2 (zhi / tol)⌉₊ := Real.rpow_natCast _ _
  rw [div_le_iff₀ htol] at h1
  rw [div_le_iff₀ (by positivity)]
  nlinarith [h1]

theorem theorem_1B_equiv_proof [Fintype Row] [DecidableEq Pep] (D : Dataset R Pep Row)
    (node : Gt → ℝ≥0∞) (β : Pep → ℝ) (w : R → Gt → ℝ) (tol : Pep → ℝ) (hβ : ∀ p, 0 < β p)
    (hσ : ∀ ρ, 0 < D.sig ρ) (htol : ∀ p, 0 < tol p) (p : Pep) :
    (∑ ρ ∈ D.rowsOf p, D.stdResid node β w ρ ^ 2 ≤ tol p ^ 2) ↔
      Real.sqrt (∑ ρ ∈ D.rowsOf p, D.scaledResid node β w ρ ^ 2) ≤ tol p * β p := by
  have hb := hβ p
  have hsum : ∑ ρ ∈ D.rowsOf p, D.stdResid node β w ρ ^ 2 =
      (∑ ρ ∈ D.rowsOf p, D.scaledResid node β w ρ ^ 2) / β p ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hp : D.pep ρ = p := (Finset.mem_filter.1 hρ).2
    have hs := hσ ρ
    simp only [Dataset.stdResid, Dataset.scaledResid, hp]
    field_simp
  rw [hsum, Real.sqrt_le_left (mul_pos (htol p) hb).le, div_le_iff₀ (by positivity), mul_pow]

theorem theorem_1B_cone_proof [Fintype Row] [DecidableEq Pep] (D : Dataset R Pep Row)
    (node : Gt → ℝ≥0∞) (p : Pep) (tol : ℝ) :
    Convex ℝ {x : (R → Gt → ℝ) × (Pep → ℝ) |
        Real.sqrt (∑ ρ ∈ D.rowsOf p, D.scaledResid node x.2 x.1 ρ ^ 2) ≤ tol * x.2 p} ∧
      ∀ (x : (R → Gt → ℝ) × (Pep → ℝ)) (tol' : ℝ), 0 ≤ x.2 p → tol ≤ tol' →
        Real.sqrt (∑ ρ ∈ D.rowsOf p, D.scaledResid node x.2 x.1 ρ ^ 2) ≤ tol * x.2 p →
        Real.sqrt (∑ ρ ∈ D.rowsOf p, D.scaledResid node x.2 x.1 ρ ^ 2) ≤ tol' * x.2 p := by
  refine ⟨?_, fun x tol' hx htol h => h.trans (mul_le_mul_of_nonneg_right htol hx)⟩
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_setOf_eq] at hx hy ⊢
  calc Real.sqrt (∑ ρ ∈ D.rowsOf p, D.scaledResid node (a • x + b • y).2 (a • x + b • y).1 ρ ^ 2)
      = Real.sqrt (∑ ρ ∈ D.rowsOf p,
          (a * D.scaledResid node x.2 x.1 ρ + b * D.scaledResid node y.2 y.1 ρ) ^ 2) := by
        simp only [LinAux.scaledResid_comb]
    _ ≤ Real.sqrt (∑ ρ ∈ D.rowsOf p, (a * D.scaledResid node x.2 x.1 ρ) ^ 2) +
          Real.sqrt (∑ ρ ∈ D.rowsOf p, (b * D.scaledResid node y.2 y.1 ρ) ^ 2) :=
        LinAux.sqrt_sum_sq_add_le (D.rowsOf p) (fun ρ => a * D.scaledResid node x.2 x.1 ρ)
          (fun ρ => b * D.scaledResid node y.2 y.1 ρ)
    _ = a * Real.sqrt (∑ ρ ∈ D.rowsOf p, D.scaledResid node x.2 x.1 ρ ^ 2) +
          b * Real.sqrt (∑ ρ ∈ D.rowsOf p, D.scaledResid node y.2 y.1 ρ ^ 2) := by
        rw [LinAux.sqrt_sum_sq_smul _ _ ha, LinAux.sqrt_sum_sq_smul _ _ hb]
    _ ≤ a * (tol * x.2 p) + b * (tol * y.2 p) :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = tol * (a • x + b • y).2 p := by
        simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring

theorem theorem_1C_nonconvex_proof :
    ∃ (D : Dataset (Fin 1) (Fin 1) (Fin 1)) (node : Fin 2 → ℝ≥0∞) (βmin βmax : Fin 1 → ℝ),
      (∀ i, 0 < D.kint i) ∧ (∀ ρ, 0 < D.time ρ) ∧ (∀ ρ, 0 < D.sig ρ) ∧
      Function.Injective node ∧ (∀ g, ENNReal.ofReal (1 / 2) ≤ node g) ∧
      (∀ p, 1 ≤ βmin p ∧ βmin p < βmax p) ∧
      ¬ ConvexOn ℝ (Dataset.domain βmin βmax) (D.chiGlobal node) := by
  let D : Dataset (Fin 1) (Fin 1) (Fin 1) :=
    { amides := fun _ => Finset.univ, kint := fun _ => 1, pep := fun _ => 0,
      time := fun _ => 1, obs := fun _ => 0, sig := fun _ => 1 }
  let node : Fin 2 → ℝ≥0∞ := ![∞, 1]
  refine ⟨D, node, fun _ => 1, fun _ => 2, fun _ => one_pos, fun _ => one_pos,
    fun _ => one_pos, ?_, ?_, fun _ => ⟨le_rfl, one_lt_two⟩, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [node]
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp [node]
    · simp [node]
  · intro hconv
    have hu : 0 < 1 - Real.exp (-1) := by
      have h := Real.exp_lt_exp.2 (show (-1 : ℝ) < 0 by norm_num)
      rw [Real.exp_zero] at h
      linarith
    have hval : ∀ x : (Fin 1 → Fin 2 → ℝ) × (Fin 1 → ℝ),
        D.chiGlobal node x = (x.1 0 1 * (1 - Real.exp (-1))) ^ 2 / x.2 0 ^ 2 := by
      intro x
      simp [Dataset.chiGlobal, Dataset.rowsOf, Dataset.scaledResid, Dataset.gridUptake, D, node,
        kernel]
    let x₁ : (Fin 1 → Fin 2 → ℝ) × (Fin 1 → ℝ) := (fun _ => ![3 / 4, 1 / 4], fun _ => 1)
    let x₂ : (Fin 1 → Fin 2 → ℝ) × (Fin 1 → ℝ) := (fun _ => ![0, 1], fun _ => 2)
    have hx₁ : x₁ ∈ (Dataset.domain (fun _ => (1 : ℝ)) (fun _ => 2) :
        Set ((Fin 1 → Fin 2 → ℝ) × (Fin 1 → ℝ))) := by
      refine ⟨fun _ => ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;>
        simp [x₁, Fin.sum_univ_two] <;> norm_num
    have hx₂ : x₂ ∈ (Dataset.domain (fun _ => (1 : ℝ)) (fun _ => 2) :
        Set ((Fin 1 → Fin 2 → ℝ) × (Fin 1 → ℝ))) := by
      refine ⟨fun _ => ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;>
        simp [x₂, Fin.sum_univ_two]
    have key := hconv.2 hx₁ hx₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    rw [hval, hval, hval] at key
    simp [x₁, x₂] at key
    generalize 1 - Real.exp (-1) = c at key hu
    ring_nf at key
    nlinarith [pow_pos hu 2]

theorem theorem_1C_hessian_proof (u β : ℝ) (hu : u ≠ 0) (hβ : 0 < β) :
    deriv (fun u' : ℝ => deriv (fun u'' : ℝ => u'' ^ 2 / β ^ 2) u') u = 2 / β ^ 2 ∧
      deriv (fun β' : ℝ => deriv (fun u'' : ℝ => u'' ^ 2 / β' ^ 2) u) β = -4 * u / β ^ 3 ∧
      deriv (fun β' : ℝ => deriv (fun β'' : ℝ => u ^ 2 / β'' ^ 2) β') β = 6 * u ^ 2 / β ^ 4 ∧
      2 / β ^ 2 * (6 * u ^ 2 / β ^ 4) - (-4 * u / β ^ 3) ^ 2 = -4 * u ^ 2 / β ^ 6 ∧
      -4 * u ^ 2 / β ^ 6 < 0 := by
  have hβ0 : β ≠ 0 := hβ.ne'
  have d1 : ∀ c x : ℝ, deriv (fun u'' : ℝ => u'' ^ 2 / c) x = 2 * x / c := by
    intro c x
    rw [HasDerivAt.deriv (HasDerivAt.div_const (hasDerivAt_pow 2 x) c)]
    ring
  have d3 : ∀ x : ℝ, x ≠ 0 → deriv (fun β'' : ℝ => u ^ 2 / β'' ^ 2) x = -2 * u ^ 2 / x ^ 3 := by
    intro x hx
    have h : HasDerivAt (fun β'' : ℝ => u ^ 2 / β'' ^ 2) _ x :=
      HasDerivAt.div (hasDerivAt_const x (u ^ 2)) (hasDerivAt_pow 2 x) (pow_ne_zero 2 hx)
    rw [HasDerivAt.deriv h]
    field_simp
    ring
  have i1 : (fun u' : ℝ => deriv (fun u'' : ℝ => u'' ^ 2 / β ^ 2) u') =
      fun u' => 2 / β ^ 2 * u' := by
    funext u'
    rw [d1]
    ring
  have i2 : (fun β' : ℝ => deriv (fun u'' : ℝ => u'' ^ 2 / β' ^ 2) u) =
      fun β' => 2 * u * (β' ^ 2)⁻¹ := by
    funext β'
    rw [d1]
    ring
  have i3 : (fun β' : ℝ => deriv (fun β'' : ℝ => u ^ 2 / β'' ^ 2) β') =ᶠ[nhds β]
      fun β' => -2 * u ^ 2 / β' ^ 3 := by
    filter_upwards [lt_mem_nhds hβ] with x hx using d3 x hx.ne'
  have hu2 : 0 < u ^ 2 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h : HasDerivAt (fun u' : ℝ => 2 / β ^ 2 * u') _ u :=
      HasDerivAt.const_mul (2 / β ^ 2) (hasDerivAt_id u)
    rw [i1, HasDerivAt.deriv h]
    simp
  · have h : HasDerivAt (fun β' : ℝ => 2 * u * (β' ^ 2)⁻¹) _ β :=
      HasDerivAt.const_mul (2 * u) (HasDerivAt.inv (hasDerivAt_pow 2 β) (pow_ne_zero 2 hβ0))
    rw [i2, HasDerivAt.deriv h]
    field_simp
    ring
  · have h : HasDerivAt (fun β' : ℝ => -2 * u ^ 2 / β' ^ 3) _ β :=
      HasDerivAt.div (hasDerivAt_const β (-2 * u ^ 2)) (hasDerivAt_pow 3 β) (pow_ne_zero 3 hβ0)
    rw [Filter.EventuallyEq.deriv_eq i3, HasDerivAt.deriv h]
    field_simp
    ring
  · field_simp
    ring
  · exact div_neg_of_neg_of_pos (by linarith) (by positivity)

theorem theorem_1C_degenerate_slice_proof (a : ℝ) :
    ConvexOn ℝ (Set.Ioi 0) (fun β : ℝ => a ^ 2 / β ^ 2) := by
  have h := (convexOn_zpow (𝕜 := ℝ) (-2)).smul (sq_nonneg a)
  convert h using 1
  funext x
  simp [zpow_neg, div_eq_mul_inv]

theorem theorem_1C_weights_proof (β βmax : ℝ) (hβ : 0 < β) (h : β ≤ βmax) :
    (βmax ^ 2)⁻¹ ≤ (βmax * β)⁻¹ ∧ (βmax * β)⁻¹ ≤ (β ^ 2)⁻¹ := by
  have hm : 0 < βmax := hβ.trans_le h
  refine ⟨inv_anti₀ (mul_pos hm hβ) ?_, inv_anti₀ (pow_pos hβ 2) ?_⟩
  · nlinarith
  · nlinarith

theorem theorem_1C_persp_proof [Fintype Row] [Fintype Pep] [DecidableEq Pep]
    (D : Dataset R Pep Row) (node : Gt → ℝ≥0∞) (βmin βmax : Pep → ℝ)
    (hβmin : ∀ p, 0 < βmin p) :
    ConvexOn ℝ (Dataset.domain βmin βmax) (D.chiPersp node βmax) ∧
      ∀ x ∈ (Dataset.domain βmin βmax : Set ((R → Gt → ℝ) × (Pep → ℝ))),
        D.chiLower node βmax x ≤ D.chiPersp node βmax x ∧
          D.chiPersp node βmax x ≤ D.chiGlobal node x := by
  refine ⟨⟨LinAux.convex_domain βmin βmax, ?_⟩, ?_⟩
  · intro x hx y hy a b ha hb hab
    simp only [Dataset.chiPersp, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    have hx0 : 0 < x.2 p := (hβmin p).trans_le (hx.2 p).1
    have hy0 : 0 < y.2 p := (hβmin p).trans_le (hy.2 p).1
    have hm : 0 < βmax p := hx0.trans_le (hx.2 p).2
    have e : βmax p * (a • x + b • y).2 p = a * (βmax p * x.2 p) + b * (βmax p * y.2 p) := by
      simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    simp only [LinAux.scaledResid_comb]
    exact LinAux.sum_qol_comb (D.rowsOf p) (fun ρ => D.scaledResid node x.2 x.1 ρ)
      (fun ρ => D.scaledResid node y.2 y.1 ρ) ha hb hab (mul_pos hm hx0) (mul_pos hm hy0)
  · intro x hx
    refine ⟨Finset.sum_le_sum fun p _ => ?_, Finset.sum_le_sum fun p _ => ?_⟩
    · have hx0 : 0 < x.2 p := (hβmin p).trans_le (hx.2 p).1
      have hle : x.2 p ≤ βmax p := (hx.2 p).2
      have hm : 0 < βmax p := hx0.trans_le hle
      exact div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (mul_pos hm hx0) (by nlinarith)
    · have hx0 : 0 < x.2 p := (hβmin p).trans_le (hx.2 p).1
      have hle : x.2 p ≤ βmax p := (hx.2 p).2
      exact div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (pow_pos hx0 2) (by nlinarith)

theorem theorem_1C_sandwich_proof [Fintype R] [Fintype Row] [Fintype Pep] [DecidableEq Pep]
    (D : Dataset R Pep Row) (node : Gt → ℝ≥0∞) (βmin βmax : Pep → ℝ) (hβmin : ∀ p, 0 < βmin p)
    (xhat : (R → Gt → ℝ) × (Pep → ℝ)) (hxhat : xhat ∈ Dataset.domain βmin βmax) :
    (∃ x ∈ (Dataset.domain βmin βmax : Set ((R → Gt → ℝ) × (Pep → ℝ))),
        D.chiPersp node βmax x = sInf (D.chiPersp node βmax '' Dataset.domain βmin βmax)) ∧
      sInf (D.chiLower node βmax '' Dataset.domain βmin βmax) ≤
        sInf (D.chiPersp node βmax '' Dataset.domain βmin βmax) ∧
      sInf (D.chiPersp node βmax '' Dataset.domain βmin βmax) ≤
        sInf (D.chiGlobal node '' Dataset.domain βmin βmax) ∧
      sInf (D.chiGlobal node '' Dataset.domain βmin βmax) ≤ D.chiGlobal node xhat := by
  have hne : (Dataset.domain βmin βmax : Set ((R → Gt → ℝ) × (Pep → ℝ))).Nonempty :=
    ⟨xhat, hxhat⟩
  have hbounds := (theorem_1C_persp_proof D node βmin βmax hβmin).2
  have hpos : ∀ x ∈ (Dataset.domain βmin βmax : Set ((R → Gt → ℝ) × (Pep → ℝ))), ∀ p,
      0 < x.2 p := fun x hx p => (hβmin p).trans_le (hx.2 p).1
  have hmpos : ∀ x ∈ (Dataset.domain βmin βmax : Set ((R → Gt → ℝ) × (Pep → ℝ))), ∀ p,
      0 < βmax p := fun x hx p => (hpos x hx p).trans_le (hx.2 p).2
  have low_nn : ∀ x ∈ (Dataset.domain βmin βmax : Set ((R → Gt → ℝ) × (Pep → ℝ))),
      0 ≤ D.chiLower node βmax x := fun x _ => Finset.sum_nonneg fun p _ =>
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  have persp_nn : ∀ x ∈ (Dataset.domain βmin βmax : Set ((R → Gt → ℝ) × (Pep → ℝ))),
      0 ≤ D.chiPersp node βmax x := fun x hx => Finset.sum_nonneg fun p _ =>
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (mul_pos (hmpos x hx p) (hpos x hx p)).le
  have glob_nn : ∀ x ∈ (Dataset.domain βmin βmax : Set ((R → Gt → ℝ) × (Pep → ℝ))),
      0 ≤ D.chiGlobal node x := fun x _ => Finset.sum_nonneg fun p _ =>
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  have bdd : ∀ f : (R → Gt → ℝ) × (Pep → ℝ) → ℝ,
      (∀ x ∈ (Dataset.domain βmin βmax : Set ((R → Gt → ℝ) × (Pep → ℝ))), 0 ≤ f x) →
      BddBelow (f '' Dataset.domain βmin βmax) := by
    intro f hf
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hf x hx
  have mono : ∀ f g : (R → Gt → ℝ) × (Pep → ℝ) → ℝ,
      (∀ x ∈ (Dataset.domain βmin βmax : Set ((R → Gt → ℝ) × (Pep → ℝ))), 0 ≤ f x) →
      (∀ x ∈ (Dataset.domain βmin βmax : Set ((R → Gt → ℝ) × (Pep → ℝ))), f x ≤ g x) →
      sInf (f '' Dataset.domain βmin βmax) ≤ sInf (g '' Dataset.domain βmin βmax) := by
    intro f g hf hfg
    refine le_csInf (hne.image g) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (csInf_le (bdd f hf) ⟨x, hx, rfl⟩).trans (hfg x hx)
  have cont : ContinuousOn (D.chiPersp node βmax) (Dataset.domain βmin βmax) := by
    unfold Dataset.chiPersp
    refine continuousOn_finset_sum _ fun p _ => ?_
    refine ContinuousOn.div (Continuous.continuousOn ?_) (Continuous.continuousOn ?_)
      fun x hx => (mul_pos (hmpos x hx p) (hpos x hx p)).ne'
    · exact continuous_finset_sum _ fun ρ _ => (LinAux.continuous_scaledResid D node ρ).pow 2
    · exact continuous_const.mul ((continuous_apply p).comp continuous_snd)
  obtain ⟨xm, hxm, hmin⟩ := (LinAux.isCompact_domain βmin βmax).exists_isMinOn hne cont
  have hleast : IsLeast (D.chiPersp node βmax '' Dataset.domain βmin βmax)
      (D.chiPersp node βmax xm) := by
    refine ⟨⟨xm, hxm, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact isMinOn_iff.1 hmin x hx
  refine ⟨⟨xm, hxm, hleast.csInf_eq.symm⟩,
    mono _ _ low_nn fun x hx => (hbounds x hx).1,
    mono _ _ persp_nn fun x hx => (hbounds x hx).2,
    csInf_le (bdd _ glob_nn) ⟨xhat, hxhat, rfl⟩⟩

end Theorem1

/-! ### Theorem 2 -/

section Theorem2

variable {R Pep Row₀ Row₁ Gt : Type*} [Fintype Gt]

theorem theorem_2_polytope_proof [Fintype R] [Fintype Pep] (D₀ : Dataset R Pep Row₀)
    (D₁ : Dataset R Pep Row₁) (S : Set R) (node : Gt → ℝ≥0∞) (βmin βmax : ℝ) (δLC : Option ℝ)
    (z : ℝ) (δ₀ : Row₀ → ℝ) (δ₁ : Row₁ → ℝ) :
    (∀ (δ : ℝ) (β₀ β₁ : Pep → ℝ), Coupling (some δ) β₀ β₁ ↔
        ∀ p, β₁ p - β₀ p ≤ δ * β₀ p ∧ β₀ p - β₁ p ≤ δ * β₀ p) ∧
      Convex ℝ (localNullGrid D₀ D₁ S node βmin βmax δLC z δ₀ δ₁) ∧
      IsCompact (localNullGrid D₀ D₁ S node βmin βmax δLC z δ₀ δ₁) := by
  refine ⟨fun δ β₀ β₁ => forall_congr' fun p => abs_sub_le_iff, ?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hx
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := hy
    refine ⟨fun i => ?_, fun i => ?_, fun i hi => ?_, fun p => ?_, fun p => ?_, ?_,
      fun ρ => ?_, fun ρ => ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply]
      exact convex_stdSimplex ℝ Gt (h1 i) (k1 i) ha hb hab
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
        Pi.smul_apply]
      exact convex_stdSimplex ℝ Gt (h2 i) (k2 i) ha hb hab
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
        Pi.smul_apply, h3 i hi, k3 i hi]
    · simp only [Prod.snd_add, Prod.smul_snd]
      exact convex_Icc βmin βmax (h4 p) (k4 p) ha hb hab
    · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply]
      exact convex_Icc βmin βmax (h5 p) (k5 p) ha hb hab
    · cases δLC with
      | none => trivial
      | some δ =>
        intro p
        have key := LinAux.abs_comb_le ha hb (h6 p) (k6 p)
        simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        convert key using 1 <;> ring_nf
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, LinAux.gridUptake_comb]
      exact LinAux.resid_comb_le ha hb hab (h7 ρ) (k7 ρ)
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, LinAux.gridUptake_comb]
      exact LinAux.resid_comb_le ha hb hab (h8 ρ) (k8 ρ)
  · have hK : IsCompact ((Set.univ.pi fun _ : R => stdSimplex ℝ Gt) ×ˢ
        (Set.univ.pi fun _ : R => stdSimplex ℝ Gt) ×ˢ
        (Set.univ.pi fun _ : Pep => Set.Icc βmin βmax) ×ˢ
        (Set.univ.pi fun _ : Pep => Set.Icc βmin βmax)) :=
      (isCompact_univ_pi fun _ => isCompact_stdSimplex ℝ Gt).prod
        ((isCompact_univ_pi fun _ => isCompact_stdSimplex ℝ Gt).prod
          ((isCompact_univ_pi fun _ => isCompact_Icc).prod
            (isCompact_univ_pi fun _ => isCompact_Icc)))
    have e : localNullGrid D₀ D₁ S node βmin βmax δLC z δ₀ δ₁ =
        (fun x : (R → Gt → ℝ) × (R → Gt → ℝ) × (Pep → ℝ) × (Pep → ℝ) => (x.1, x.2.2.1)) ⁻¹'
            D₀.feasSet node (fun _ => βmin) (fun _ => βmax) z δ₀ ∩
          (fun x : (R → Gt → ℝ) × (R → Gt → ℝ) × (Pep → ℝ) × (Pep → ℝ) => (x.2.1, x.2.2.2)) ⁻¹'
            D₁.feasSet node (fun _ => βmin) (fun _ => βmax) z δ₁ ∩
          (⋂ i ∈ Sᶜ, {x | x.2.1 i = x.1 i}) ∩ {x | Coupling δLC x.2.2.1 x.2.2.2} := by
      ext x
      simp only [localNullGrid, Dataset.feasSet, Dataset.domain, Set.mem_preimage,
        Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq, Set.mem_compl_iff]
      tauto
    have hc : IsClosed (localNullGrid D₀ D₁ S node βmin βmax δLC z δ₀ δ₁) := by
      rw [e]
      refine ((((LinAux.isClosed_feasSet D₀ node _ _ z δ₀).preimage (by fun_prop)).inter
        ((LinAux.isClosed_feasSet D₁ node _ _ z δ₁).preimage (by fun_prop))).inter
        (isClosed_biInter fun i _ => isClosed_eq (by fun_prop) (by fun_prop))).inter ?_
      cases δLC with
      | none => simp [Coupling]
      | some δ =>
        simp only [Coupling, Set.setOf_forall]
        exact isClosed_iInter fun p => isClosed_le (by fun_prop) (by fun_prop)
    refine hK.of_isClosed_subset hc fun x hx => ?_
    simp only [Set.mem_prod, Set.mem_univ_pi]
    exact ⟨hx.1, hx.2.1, hx.2.2.2.1, hx.2.2.2.2.1⟩

theorem theorem_2_baseline_proof (D₀ : Dataset R Pep Row₀) (D₁ : Dataset R Pep Row₁) (S : Set R)
    (node : Gt → ℝ≥0∞) (βmin βmax : ℝ) (δLC : Option ℝ) (δ₀ : Row₀ → ℝ) (δ₁ : Row₁ → ℝ)
    (hfeas : ∃ z, 0 ≤ z ∧ (localNullGrid D₀ D₁ S node βmin βmax δLC z δ₀ δ₁).Nonempty) :
    sInf {z | 0 ≤ z ∧ (D₀.feasSet node (fun _ => βmin) (fun _ => βmax) z δ₀).Nonempty} ≤
        sInf {z | 0 ≤ z ∧ (localNullGrid D₀ D₁ S node βmin βmax δLC z δ₀ δ₁).Nonempty} ∧
      sInf {z | 0 ≤ z ∧ (D₁.feasSet node (fun _ => βmin) (fun _ => βmax) z δ₁).Nonempty} ≤
        sInf {z | 0 ≤ z ∧ (localNullGrid D₀ D₁ S node βmin βmax δLC z δ₀ δ₁).Nonempty} := by
  obtain ⟨z₀, hz₀, hne⟩ := hfeas
  have hB : ({z | 0 ≤ z ∧ (localNullGrid D₀ D₁ S node βmin βmax δLC z δ₀ δ₁).Nonempty} :
      Set ℝ).Nonempty := ⟨z₀, hz₀, hne⟩
  have bdd : ∀ P : ℝ → Prop, BddBelow {z : ℝ | 0 ≤ z ∧ P z} := fun P => ⟨0, fun z hz => hz.1⟩
  refine ⟨csInf_le_csInf (bdd _) hB ?_, csInf_le_csInf (bdd _) hB ?_⟩
  · rintro z ⟨hz, x, hx⟩
    exact ⟨hz, (x.1, x.2.2.1), ⟨fun i => hx.1 i, fun p => hx.2.2.2.1 p⟩,
      fun ρ => hx.2.2.2.2.2.2.1 ρ⟩
  · rintro z ⟨hz, x, hx⟩
    exact ⟨hz, (x.2.1, x.2.2.2), ⟨fun i => hx.2.1 i, fun p => hx.2.2.2.2.1 p⟩,
      fun ρ => hx.2.2.2.2.2.2.2 ρ⟩

end Theorem2

end HDXCone
