-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HDXCone.Defs
public import Mathlib.Topology.Order.Compact

/-!
# Proofs: Corollary 1D, Section 2.1/2.2 scope examples, Theorems 4A-4C, Theorem 5,
Section 2.4 examples and Open Question 7.2

Each `X_proof` has exactly the statement of row `X` of `HDXCone.Paper.Statements`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace HDXCone

namespace ScoreAux

/-- The finite-grid feasible set (any slack) is compact: a closed subset of
`(Δ)^R × ∏_p [β_min p, β_max p]`. -/
theorem feasSet_isCompact {R Pep Row Gt : Type*} [Fintype R] [Fintype Pep] [Fintype Gt]
    (D : Dataset R Pep Row) (node : Gt → ℝ≥0∞) (βmin βmax : Pep → ℝ) (z : ℝ) (δ : Row → ℝ) :
    IsCompact (D.feasSet node βmin βmax z δ) := by
  have hK : IsCompact ((Set.univ.pi fun _ : R => stdSimplex ℝ Gt) ×ˢ
      (Set.univ.pi fun p => Set.Icc (βmin p) (βmax p))) :=
    (isCompact_univ_pi fun _ => isCompact_stdSimplex ℝ Gt).prod
      (isCompact_univ_pi fun _ => isCompact_Icc)
  have hsub : D.feasSet node βmin βmax z δ ⊆ (Set.univ.pi fun _ : R => stdSimplex ℝ Gt) ×ˢ
      (Set.univ.pi fun p => Set.Icc (βmin p) (βmax p)) := fun x hx =>
    Set.mem_prod.mpr ⟨Set.mem_univ_pi.mpr fun i => hx.1.1 i, Set.mem_univ_pi.mpr fun p => hx.1.2 p⟩
  have hcg : ∀ ρ, Continuous fun x : (R → Gt → ℝ) × (Pep → ℝ) => D.gridUptake node x.1 ρ := by
    intro ρ
    unfold Dataset.gridUptake
    fun_prop
  have heq : D.feasSet node βmin βmax z δ = ((Set.univ.pi fun _ : R => stdSimplex ℝ Gt) ×ˢ
      (Set.univ.pi fun p => Set.Icc (βmin p) (βmax p))) ∩
      ⋂ ρ, {x : (R → Gt → ℝ) × (Pep → ℝ) |
        |x.2 (D.pep ρ) * D.obs ρ - D.gridUptake node x.1 ρ| ≤ z * x.2 (D.pep ρ) * D.sig ρ + δ ρ} := by
    ext x
    refine ⟨fun hx => ⟨hsub hx, Set.mem_iInter.mpr fun ρ => hx.2 ρ⟩, fun hx => ?_⟩
    obtain ⟨hk, hr⟩ := hx
    obtain ⟨hk1, hk2⟩ := Set.mem_prod.mp hk
    exact ⟨⟨fun i => Set.mem_univ_pi.mp hk1 i, fun p => Set.mem_univ_pi.mp hk2 p⟩,
      fun ρ => Set.mem_iInter.mp hr ρ⟩
  refine hK.of_isClosed_subset ?_ hsub
  rw [heq]
  refine hK.isClosed.inter (isClosed_iInter fun ρ => isClosed_le ?_ ?_)
  · exact (((continuous_apply _).comp continuous_snd).mul continuous_const |>.sub (hcg ρ)).abs
  · exact ((continuous_const.mul ((continuous_apply _).comp continuous_snd)).mul
      continuous_const).add continuous_const

/-- A simplex weight vector gives a log-protection score bounded by `|RT| ∑_g |ln P_g|`. -/
theorem score_abs_le {R Gt : Type*} [Fintype Gt] (Pg : Gt → ℝ) (RT : ℝ) (w : R → Gt → ℝ)
    (i : R) (hw : w i ∈ stdSimplex ℝ Gt) :
    |logProtScore Pg RT w i| ≤ |RT| * ∑ g, |Real.log (Pg g)| := by
  unfold logProtScore
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g _ => ?_)
  have h0 : 0 ≤ w i g := hw.1 g
  have h1 : w i g ≤ 1 := by
    have := Finset.single_le_sum (f := w i) (fun g _ => hw.1 g) (Finset.mem_univ g)
    rwa [hw.2] at this
  rw [abs_mul, abs_of_nonneg h0]
  exact mul_le_of_le_one_left (abs_nonneg _) h1

/-- Widths `sup - inf` of a uniformly bounded real function shrink on a nonempty subset. -/
theorem width_mono {α : Type*} (f : α → ℝ) (A B : Set α) (hAB : A ⊆ B) (hA : A.Nonempty)
    (C : ℝ) (hb : ∀ w ∈ B, |f w| ≤ C) :
    sSup (f '' A) - sInf (f '' A) ≤ sSup (f '' B) - sInf (f '' B) := by
  have hsub : f '' A ⊆ f '' B := Set.image_mono hAB
  have hne : (f '' A).Nonempty := hA.image f
  have habove : BddAbove (f '' B) := ⟨C, by
    rintro _ ⟨w, hw, rfl⟩
    exact (le_abs_self _).trans (hb w hw)⟩
  have hbelow : BddBelow (f '' B) := ⟨-C, by
    rintro _ ⟨w, hw, rfl⟩
    exact (abs_le.mp (hb w hw)).1⟩
  have h1 := csSup_le_csSup habove hne hsub
  have h2 := csInf_le_csInf hbelow hne hsub
  linarith

end ScoreAux

/-! ## Corollary 1D -/

theorem corollary_1D_exact_proof {R Gt : Type*} [Fintype Gt] (I : Finset R) (m : R → ℝ)
    (hm : ∀ i, 0 < m i) (c : R → Gt → ℝ) :
    (∀ w : R → Gt → ℝ, (∀ i, w i ∈ stdSimplex ℝ Gt) →
        (∑ i ∈ I, m i * ∑ g, w i g * c i g = ∑ i ∈ I, ∑ g, (m i * w i g) * c i g) ∧
        (∀ i g, 0 ≤ m i * w i g) ∧ ∀ i, ∑ g, m i * w i g = m i) ∧
      ∀ wt : R → Gt → ℝ, (∀ i g, 0 ≤ wt i g) → (∀ i, ∑ g, wt i g = m i) →
        ∃ w : R → Gt → ℝ, (∀ i, w i ∈ stdSimplex ℝ Gt) ∧ ∀ i g, wt i g = m i * w i g := by
  refine ⟨fun w hw => ⟨?_, ?_, ?_⟩, fun wt hwt hsum => ?_⟩
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => by ring
  · exact fun i g => mul_nonneg (hm i).le ((hw i).1 g)
  · intro i
    rw [← Finset.mul_sum, (hw i).2, mul_one]
  · refine ⟨fun i g => wt i g / m i, fun i => ⟨fun g => div_nonneg (hwt i g) (hm i).le, ?_⟩,
      fun i g => ?_⟩
    · rw [← Finset.sum_div, hsum i, div_self (hm i).ne']
    · rw [mul_div_cancel₀ _ (hm i).ne']

theorem corollary_1D_drift_proof {Gt : Type*} (w : Gt → ℝ) (hw : ∀ g, 0 ≤ w g) (m₀ m₁ δ : ℝ)
    (hm₀ : 0 < m₀) (hlo : 1 - δ ≤ m₁ / m₀) (hhi : m₁ / m₀ ≤ 1 + δ) (g : Gt) :
    (1 - δ) * (m₀ * w g) ≤ m₁ * w g ∧ m₁ * w g ≤ (1 + δ) * (m₀ * w g) := by
  have h1 : (1 - δ) * m₀ ≤ m₁ := (le_div_iff₀ hm₀).mp hlo
  have h2 : m₁ ≤ (1 + δ) * m₀ := (div_le_iff₀ hm₀).mp hhi
  constructor
  · calc (1 - δ) * (m₀ * w g) = ((1 - δ) * m₀) * w g := by ring
      _ ≤ m₁ * w g := mul_le_mul_of_nonneg_right h1 (hw g)
  · calc m₁ * w g ≤ ((1 + δ) * m₀) * w g := mul_le_mul_of_nonneg_right h2 (hw g)
      _ = (1 + δ) * (m₀ * w g) := by ring

/-! ## Section 2.1 and 2.2 scope examples -/

theorem sec2_1_coupled_backexchange_proof (κ₁ κ₂ : ℝ) (h₁ : 0 < κ₁) (h₂ : 0 < κ₂)
    (hne : κ₁ ≠ κ₂) :
    (¬ ∃ c : ℝ, ∀ t : ℝ, 0 < t →
        0.6 * (1 - Real.exp (-(κ₁ * t))) + 0.9 * (1 - Real.exp (-(κ₂ * t))) =
          c * (0.9 * (1 - Real.exp (-(κ₁ * t))) + 0.6 * (1 - Real.exp (-(κ₂ * t))))) ∧
      ¬ ∀ t : ℝ, 0 < t →
        0.6 * (1 - Real.exp (-(κ₁ * t))) + 0.9 * (1 - Real.exp (-(κ₂ * t))) =
          0.9 * (1 - Real.exp (-(κ₁ * t))) + 0.6 * (1 - Real.exp (-(κ₂ * t))) := by
  have h06 : (0.6 : ℝ) = 3 / 5 := by norm_num
  have h09 : (0.9 : ℝ) = 9 / 10 := by norm_num
  have hsq : ∀ κ : ℝ, Real.exp (-(κ * 2)) = Real.exp (-(κ * 1)) ^ 2 := fun κ => by
    rw [sq, ← Real.exp_add]
    ring_nf
  have hxy : Real.exp (-(κ₁ * 1)) ≠ Real.exp (-(κ₂ * 1)) := by
    intro h
    have := Real.exp_injective h
    apply hne
    linarith
  have hx1 : Real.exp (-(κ₁ * 1)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hy1 : Real.exp (-(κ₂ * 1)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [h06, h09]
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc⟩
    have e1 := hc 1 one_pos
    have e2 := hc 2 two_pos
    rw [hsq κ₁, hsq κ₂] at e2
    have key : (9 / 10 - 3 / 5 * c) * (1 - Real.exp (-(κ₂ * 1))) *
        (Real.exp (-(κ₂ * 1)) - Real.exp (-(κ₁ * 1))) = 0 := by
      linear_combination e2 - (1 + Real.exp (-(κ₁ * 1))) * e1
    have hβ : 9 / 10 - 3 / 5 * c = 0 := by
      rcases mul_eq_zero.mp key with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact h
        · exfalso
          linarith
      · exfalso
        exact hxy (by linarith)
    have hα : (3 / 5 - 9 / 10 * c) * (1 - Real.exp (-(κ₁ * 1))) = 0 := by
      linear_combination e1 - (1 - Real.exp (-(κ₂ * 1))) * hβ
    rcases mul_eq_zero.mp hα with h | h
    · linarith
    · linarith
  · intro h
    have e1 := h 1 one_pos
    exact hxy (by linarith)

theorem sec2_2_rate_shift_proof :
    (∀ t : ℝ, 0 < t → (1 - Real.exp (-(2 * t))) / (1 - Real.exp (-t)) = 1 + Real.exp (-t)) ∧
      ¬ ∃ c : ℝ, ∀ t : ℝ, 0 < t → 1 - Real.exp (-(2 * t)) = c * (1 - Real.exp (-t)) := by
  have key : ∀ t : ℝ,
      1 - Real.exp (-(2 * t)) = (1 + Real.exp (-t)) * (1 - Real.exp (-t)) := by
    intro t
    have : Real.exp (-(2 * t)) = Real.exp (-t) * Real.exp (-t) := by
      rw [← Real.exp_add]
      ring_nf
    rw [this]
    ring
  have hpos : ∀ t : ℝ, 0 < t → 1 - Real.exp (-t) ≠ 0 := fun t ht => by
    have := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
    exact (sub_pos.mpr this).ne'
  refine ⟨fun t ht => by rw [key t, mul_div_cancel_right₀ _ (hpos t ht)], ?_⟩
  rintro ⟨c, hc⟩
  have h1 := hc 1 one_pos
  have h2 := hc 2 two_pos
  rw [key 1] at h1
  rw [key 2] at h2
  have e1 : 1 + Real.exp (-1) = c := mul_right_cancel₀ (hpos 1 one_pos) h1
  have e2 : 1 + Real.exp (-2) = c := mul_right_cancel₀ (hpos 2 two_pos) h2
  have : Real.exp (-1) = Real.exp (-2) := by linarith
  have := Real.exp_injective this
  norm_num at this

/-! ## Theorem 4 -/

theorem theorem_4A_proof {R Pep Row Gt : Type*} [Fintype R] [Fintype Pep] [Fintype Gt]
    (D : Dataset R Pep Row) (Pg : Gt → ℝ) (RT : ℝ) (βmin βmax : Pep → ℝ) (z : ℝ) (i : R)
    (hne : (D.feasSet (fun g => ENNReal.ofReal (Pg g)) βmin βmax z 0).Nonempty) :
    IsLinearMap ℝ (fun w : R → Gt → ℝ => logProtScore Pg RT w i) ∧
      ∃ xlo ∈ D.feasSet (fun g => ENNReal.ofReal (Pg g)) βmin βmax z 0,
        ∃ xhi ∈ D.feasSet (fun g => ENNReal.ofReal (Pg g)) βmin βmax z 0,
          ∀ x ∈ D.feasSet (fun g => ENNReal.ofReal (Pg g)) βmin βmax z 0,
            logProtScore Pg RT xlo.1 i ≤ logProtScore Pg RT x.1 i ∧
              logProtScore Pg RT x.1 i ≤ logProtScore Pg RT xhi.1 i := by
  have hK := ScoreAux.feasSet_isCompact D (fun g => ENNReal.ofReal (Pg g)) βmin βmax z 0
  have hcont : Continuous (fun x : (R → Gt → ℝ) × (Pep → ℝ) => logProtScore Pg RT x.1 i) := by
    unfold logProtScore
    fun_prop
  obtain ⟨xlo, hxlo, hmin⟩ := hK.exists_isMinOn hne hcont.continuousOn
  obtain ⟨xhi, hxhi, hmax⟩ := hK.exists_isMaxOn hne hcont.continuousOn
  refine ⟨⟨fun x y => ?_, fun c x => ?_⟩, xlo, hxlo, xhi, hxhi, fun x hx =>
    ⟨isMinOn_iff.mp hmin x hx, isMaxOn_iff.mp hmax x hx⟩⟩
  · simp only [logProtScore, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  · simp only [logProtScore, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => by ring

theorem theorem_4B_swap_proof {R Pep : Type*} [DecidableEq R] (amides : Pep → Finset R)
    (i j : R) (hij : ∀ p, i ∈ amides p ↔ j ∈ amides p) (ν : R → Measure ℝ) (t : ℝ) (p : Pep) :
    ∑ a ∈ amides p, ∫ κ, (1 - Real.exp (-(κ * t))) ∂(ν (Equiv.swap i j a)) =
      ∑ a ∈ amides p, ∫ κ, (1 - Real.exp (-(κ * t))) ∂(ν a) := by
  refine Finset.sum_equiv (Equiv.swap i j) (fun a => ?_) (fun a _ => rfl)
  by_cases hai : a = i
  · subst hai
    rw [Equiv.swap_apply_left]
    exact hij p
  · by_cases haj : a = j
    · subst haj
      rw [Equiv.swap_apply_right]
      exact (hij p).symm
    · rw [Equiv.swap_apply_of_ne_of_ne hai haj]

theorem theorem_4B_support_proof (ki kj Pmin Pmax : ℝ) (hki : 0 < ki) (hkj : 0 < kj)
    (hPmin : 0 < Pmin) (hPmax : 0 < Pmax) (hcond : max ki kj / Pmax ≤ min ki kj / Pmin) (κ : ℝ)
    (hκ : κ ∈ Set.Icc (max ki kj / Pmax) (min ki kj / Pmin)) :
    ki / κ ∈ Set.Icc Pmin Pmax ∧ kj / κ ∈ Set.Icc Pmin Pmax := by
  obtain ⟨hlo, hhi⟩ := hκ
  have hκpos : 0 < κ := lt_of_lt_of_le (div_pos (lt_max_of_lt_left hki) hPmax) hlo
  have aux : ∀ k : ℝ, k ≤ max ki kj → min ki kj ≤ k → k / κ ∈ Set.Icc Pmin Pmax := by
    intro k hkmax hkmin
    constructor
    · rw [le_div_iff₀ hκpos]
      have h := hhi.trans (div_le_div_of_nonneg_right hkmin hPmin.le)
      rw [le_div_iff₀ hPmin] at h
      linarith
    · rw [div_le_iff₀ hκpos]
      have h := (div_le_div_of_nonneg_right hkmax hPmax.le).trans hlo
      rw [div_le_iff₀ hPmax] at h
      linarith
  exact ⟨aux ki (le_max_left _ _) (min_le_left _ _), aux kj (le_max_right _ _) (min_le_right _ _)⟩

theorem theorem_4C_equiv_proof {M : Type*} (obs sig Dlo Dhi : M → ℝ) (z βmin βmax : ℝ)
    (hz : 0 ≤ z) (hsig : ∀ m, 0 < sig m) (hle : ∀ m, Dlo m ≤ Dhi m) (hβmin : 0 < βmin) :
    (∃ β ∈ Set.Icc βmin βmax, ∀ m, ∃ Dpred ∈ Set.Icc (Dlo m) (Dhi m),
        |obs m - β⁻¹ * Dpred| ≤ z * sig m) ↔
      ∃ β ∈ Set.Icc βmin βmax, ∀ m,
        Dlo m ≤ β * (obs m + z * sig m) ∧ β * (obs m - z * sig m) ≤ Dhi m := by
  constructor
  · rintro ⟨β, hβ, h⟩
    have hβpos : 0 < β := hβmin.trans_le hβ.1
    have e : ∀ u : ℝ, β * (β⁻¹ * u) = u := fun u => by
      rw [← mul_assoc, mul_inv_cancel₀ hβpos.ne', one_mul]
    refine ⟨β, hβ, fun m => ?_⟩
    obtain ⟨Dp, ⟨hlo, hhi⟩, habs⟩ := h m
    obtain ⟨h1, h2⟩ := abs_le.mp habs
    constructor
    · have h3 : β⁻¹ * Dp ≤ obs m + z * sig m := by linarith
      have h4 := mul_le_mul_of_nonneg_left h3 hβpos.le
      rw [e] at h4
      linarith
    · have h3 : obs m - z * sig m ≤ β⁻¹ * Dp := by linarith
      have h4 := mul_le_mul_of_nonneg_left h3 hβpos.le
      rw [e] at h4
      linarith
  · rintro ⟨β, hβ, h⟩
    have hβpos : 0 < β := hβmin.trans_le hβ.1
    have e : ∀ u : ℝ, β⁻¹ * (β * u) = u := fun u => by
      rw [← mul_assoc, inv_mul_cancel₀ hβpos.ne', one_mul]
    refine ⟨β, hβ, fun m => ?_⟩
    obtain ⟨h1, h2⟩ := h m
    have hzs : 0 ≤ z * sig m := mul_nonneg hz (hsig m).le
    have hband : β * (obs m - z * sig m) ≤ β * (obs m + z * sig m) :=
      mul_le_mul_of_nonneg_left (by linarith) hβpos.le
    refine ⟨max (Dlo m) (β * (obs m - z * sig m)), ⟨le_max_left _ _, max_le (hle m) h2⟩, ?_⟩
    have hDp1 : β * (obs m - z * sig m) ≤ max (Dlo m) (β * (obs m - z * sig m)) :=
      le_max_right _ _
    have hDp2 : max (Dlo m) (β * (obs m - z * sig m)) ≤ β * (obs m + z * sig m) :=
      max_le h1 hband
    have hinv : 0 ≤ β⁻¹ := inv_nonneg.mpr hβpos.le
    have e1 := mul_le_mul_of_nonneg_left hDp1 hinv
    have e2 := mul_le_mul_of_nonneg_left hDp2 hinv
    rw [e] at e1 e2
    rw [abs_le]
    constructor <;> linarith

theorem theorem_4C_timewise_proof {R : Type*} (I : Finset R) (k : R → ℝ) (t : ℝ)
    (Plo Phi P : R → ℝ) (hk : ∀ i, 0 ≤ k i) (ht : 0 ≤ t) (hPlo : ∀ i, 0 < Plo i)
    (hP : ∀ i, P i ∈ Set.Icc (Plo i) (Phi i)) :
    ∑ i ∈ I, (1 - Real.exp (-(k i * t / Phi i))) ≤ ∑ i ∈ I, (1 - Real.exp (-(k i * t / P i))) ∧
      ∑ i ∈ I, (1 - Real.exp (-(k i * t / P i))) ≤
        ∑ i ∈ I, (1 - Real.exp (-(k i * t / Plo i))) := by
  have hkt : ∀ i, 0 ≤ k i * t := fun i => mul_nonneg (hk i) ht
  have hPpos : ∀ i, 0 < P i := fun i => (hPlo i).trans_le (hP i).1
  constructor
  · refine Finset.sum_le_sum fun i _ => ?_
    have h := div_le_div_of_nonneg_left (hkt i) (hPpos i) (hP i).2
    have := Real.exp_le_exp.mpr (neg_le_neg h)
    linarith
  · refine Finset.sum_le_sum fun i _ => ?_
    have h := div_le_div_of_nonneg_left (hkt i) (hPlo i) (hP i).1
    have := Real.exp_le_exp.mpr (neg_le_neg h)
    linarith

/-! ## Theorem 5 -/

theorem theorem_5_proof {R Pep PepAdd Row RowAdd Gt : Type*} [Fintype Gt]
    (D : Dataset R Pep Row) (D' : Dataset R (Pep ⊕ PepAdd) (Row ⊕ RowAdd)) (hext : D'.Extends D)
    (Pg : Gt → ℝ) (βmin βmax : Pep → ℝ) (βmin' βmax' : Pep ⊕ PepAdd → ℝ)
    (hbox : ∀ p, βmin' (.inl p) = βmin p ∧ βmax' (.inl p) = βmax p)
    (Cal : Set ((R → Gt → ℝ) × (Pep → ℝ))) (z : ℝ) :
    Prod.fst '' augmentedFeasSet D' (fun g => ENNReal.ofReal (Pg g)) βmin' βmax' z Cal ⊆
        Prod.fst '' D.feasSet (fun g => ENNReal.ofReal (Pg g)) βmin βmax z 0 ∧
      ((augmentedFeasSet D' (fun g => ENNReal.ofReal (Pg g)) βmin' βmax' z Cal).Nonempty →
        ∀ (RT : ℝ), 0 ≤ RT → ∀ i : R,
          sSup ((fun w => logProtScore Pg RT w i) ''
              (Prod.fst '' augmentedFeasSet D' (fun g => ENNReal.ofReal (Pg g)) βmin' βmax' z Cal)) -
            sInf ((fun w => logProtScore Pg RT w i) ''
              (Prod.fst '' augmentedFeasSet D' (fun g => ENNReal.ofReal (Pg g)) βmin' βmax' z Cal)) ≤
          sSup ((fun w => logProtScore Pg RT w i) ''
              (Prod.fst '' D.feasSet (fun g => ENNReal.ofReal (Pg g)) βmin βmax z 0)) -
            sInf ((fun w => logProtScore Pg RT w i) ''
              (Prod.fst '' D.feasSet (fun g => ENNReal.ofReal (Pg g)) βmin βmax z 0))) ∧
      ∀ (wstar : R → Gt → ℝ) (βstar : Pep ⊕ PepAdd → ℝ),
        (wstar, fun p => βstar (.inl p)) ∈ D.feasSet (fun g => ENNReal.ofReal (Pg g)) βmin βmax z 0 →
        (wstar, fun p => βstar (.inl p)) ∈ Cal →
        (∀ p, βstar (.inr p) ∈ Set.Icc (βmin' (.inr p)) (βmax' (.inr p))) →
        (∀ ρ, |βstar (D'.pep (.inr ρ)) * D'.obs (.inr ρ) -
            D'.gridUptake (fun g => ENNReal.ofReal (Pg g)) wstar (.inr ρ)| ≤
          z * βstar (D'.pep (.inr ρ)) * D'.sig (.inr ρ)) →
        wstar ∈ Prod.fst '' augmentedFeasSet D' (fun g => ENNReal.ofReal (Pg g)) βmin' βmax' z Cal := by
  obtain ⟨hamid, hkint, hpep, htime, hobs, hsig⟩ := hext
  have hgrid : ∀ (node : Gt → ℝ≥0∞) (w : R → Gt → ℝ) (ρ : Row),
      D'.gridUptake node w (.inl ρ) = D.gridUptake node w ρ := by
    intro node w ρ
    simp only [Dataset.gridUptake, hpep, hamid, htime, hkint]
  have hrow : ∀ (node : Gt → ℝ≥0∞) (w : R → Gt → ℝ) (β : Pep ⊕ PepAdd → ℝ) (ρ : Row),
      (|β (D'.pep (.inl ρ)) * D'.obs (.inl ρ) - D'.gridUptake node w (.inl ρ)| ≤
          z * β (D'.pep (.inl ρ)) * D'.sig (.inl ρ) + (0 : Row ⊕ RowAdd → ℝ) (.inl ρ)) ↔
        (|β (.inl (D.pep ρ)) * D.obs ρ - D.gridUptake node w ρ| ≤
          z * β (.inl (D.pep ρ)) * D.sig ρ + (0 : Row → ℝ) ρ) := by
    intro node w β ρ
    rw [hgrid, hpep, hobs, hsig, Pi.zero_apply, Pi.zero_apply]
  have hproj : ∀ x ∈ augmentedFeasSet D' (fun g => ENNReal.ofReal (Pg g)) βmin' βmax' z Cal,
      (x.1, fun p => x.2 (.inl p)) ∈ D.feasSet (fun g => ENNReal.ofReal (Pg g)) βmin βmax z 0 := by
    rintro x ⟨⟨⟨hw, hβ⟩, hr⟩, -⟩
    refine ⟨⟨hw, fun p => ?_⟩, fun ρ => (hrow _ x.1 x.2 ρ).mp (hr (.inl ρ))⟩
    have := hβ (.inl p)
    rw [(hbox p).1, (hbox p).2] at this
    exact this
  have part1 : Prod.fst '' augmentedFeasSet D' (fun g => ENNReal.ofReal (Pg g)) βmin' βmax' z Cal ⊆
      Prod.fst '' D.feasSet (fun g => ENNReal.ofReal (Pg g)) βmin βmax z 0 := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, hproj x hx, rfl⟩
  refine ⟨part1, ?_, ?_⟩
  · rintro ⟨x, hx⟩ RT _ i
    refine ScoreAux.width_mono _ _ _ part1 ⟨x.1, x, hx, rfl⟩ (|RT| * ∑ g, |Real.log (Pg g)|) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ScoreAux.score_abs_le Pg RT y.1 i (hy.1.1 i)
  · intro wstar βstar hold hcal hboxnew hrownew
    refine ⟨(wstar, βstar), ⟨⟨⟨hold.1.1, fun p => ?_⟩, fun ρ => ?_⟩, hcal⟩, rfl⟩
    · cases p with
      | inl p =>
        have := hold.1.2 p
        show βstar (.inl p) ∈ Set.Icc (βmin' (.inl p)) (βmax' (.inl p))
        rw [(hbox p).1, (hbox p).2]
        exact this
      | inr p => exact hboxnew p
    · cases ρ with
      | inl ρ => exact (hrow _ wstar βstar ρ).mpr (hold.2 ρ)
      | inr ρ =>
        show _ ≤ _ + (0 : Row ⊕ RowAdd → ℝ) (.inr ρ)
        rw [Pi.zero_apply, add_zero]
        exact hrownew ρ

/-! ## Section 2.4 examples -/

theorem sec2_4_cleavage_example_proof :
    exchangeable (fun _ => false) 1 6 = {3, 4, 5, 6} ∧
      exchangeable (fun _ => false) 1 3 ∪ exchangeable (fun _ => false) 4 6 = {3, 6} := by
  refine ⟨?_, ?_⟩
  · ext x
    simp only [exchangeable, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_singleton, and_true]
    omega
  · ext x
    simp only [exchangeable, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_insert, Finset.mem_singleton, and_true]
    omega

theorem sec2_4_ambiguity_example_proof :
    (1.0 : ℝ)⁻¹ * 0.4 = 0.4 ∧ (1.5 : ℝ)⁻¹ * 0.6 = 0.4 ∧ (0.4 : ℝ) + 0.6 = 0.6 + 0.4 := by
  norm_num

/-! ## Open Question 7.2 -/

open Classical in
theorem oq_7_2_isolated_le_proof (B : ℕ) (hB : 1 ≤ B) (a c : Fin B → ℤ) (hac : ∀ b, a b ≤ c b) :
    ((Finset.univ.biUnion (fun b => Finset.Icc (a b) (c b))).filter (fun x =>
        ∀ y ∈ Finset.univ.biUnion (fun b => Finset.Icc (a b) (c b)), y ≠ x →
          (Finset.univ.filter (fun b => x ∈ Finset.Icc (a b) (c b))) ≠
            Finset.univ.filter (fun b => y ∈ Finset.Icc (a b) (c b)))).card ≤ 2 * B - 1 := by
  have huniv : (Finset.univ : Finset (Fin B)).Nonempty := ⟨⟨0, hB⟩, Finset.mem_univ _⟩
  have hne : (Finset.univ.image fun b => c b + 1).Nonempty := huniv.image _
  have hMmem : (Finset.univ.image fun b => c b + 1).max' hne ∈
      Finset.univ.image fun b => c b + 1 := Finset.max'_mem _ _
  have hMge : ∀ b, c b + 1 ≤ (Finset.univ.image fun b => c b + 1).max' hne := fun b =>
    Finset.le_max' _ _ (Finset.mem_image_of_mem (fun b => c b + 1) (Finset.mem_univ b))
  refine (Finset.card_le_card (t := Finset.univ.image a ∪
      (Finset.univ.image fun b => c b + 1).erase
        ((Finset.univ.image fun b => c b + 1).max' hne)) ?_).trans ?_
  · intro x hx
    simp only [Finset.mem_filter] at hx
    obtain ⟨hxU, hiso⟩ := hx
    obtain ⟨b0, -, hb0⟩ := Finset.mem_biUnion.mp hxU
    rw [Finset.mem_Icc] at hb0
    have hxM : x ≠ (Finset.univ.image fun b => c b + 1).max' hne := by
      have := hMge b0
      omega
    by_contra hcon
    have hna : ∀ b, a b ≠ x := fun b hb =>
      hcon (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hb⟩)))
    have hnc : ∀ b, c b + 1 ≠ x := fun b hb =>
      hcon (Finset.mem_union.mpr
        (Or.inr (Finset.mem_erase.mpr ⟨hxM, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hb⟩⟩)))
    have hinc : ∀ b, (x - 1 ∈ Finset.Icc (a b) (c b) ↔ x ∈ Finset.Icc (a b) (c b)) := by
      intro b
      have h1 := hna b
      have h2 := hnc b
      simp only [Finset.mem_Icc]
      omega
    have hy : x - 1 ∈ Finset.univ.biUnion (fun b => Finset.Icc (a b) (c b)) :=
      Finset.mem_biUnion.mpr ⟨b0, Finset.mem_univ _, (hinc b0).mpr (Finset.mem_Icc.mpr hb0)⟩
    apply hiso (x - 1) hy (by omega)
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hinc b).symm
  · have hA : (Finset.univ.image a).card ≤ B :=
      Finset.card_image_le.trans (Finset.card_fin B).le
    have hC : (Finset.univ.image fun b => c b + 1).card ≤ B :=
      Finset.card_image_le.trans (Finset.card_fin B).le
    have hCpos : 1 ≤ (Finset.univ.image fun b => c b + 1).card := Finset.card_pos.mpr hne
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_erase_of_mem hMmem]
    omega

end HDXCone
