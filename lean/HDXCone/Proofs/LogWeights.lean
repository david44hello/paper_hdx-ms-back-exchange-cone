-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HDXCone.Defs
public import HDXCone.Proofs.LogBounds
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
A log grid has finite nodes indexed from 0 to n and a last atom at infinity.
The coordinate x = 1/P sends that atom to 0. We choose the first cell containing
each x, interpolate linearly in log P there, and assign the tail to the last atom.
-/

open Real Set MeasureTheory Finset
noncomputable section
namespace HDXCone.LogGrid

private def stop (n : ℕ) (s : ℕ → ℝ) (j : ℕ) (x : ℝ) : Prop :=
  exp (-s (j + 1)) ≤ x ∨ n ≤ j

private lemma stop_exists (n : ℕ) (s : ℕ → ℝ) (x : ℝ) : ∃ j, stop n s j x :=
  ⟨n, Or.inr le_rfl⟩

open scoped Classical in
private def cell (n : ℕ) (s : ℕ → ℝ) (x : ℝ) := Nat.find (stop_exists n s x)

private def blend (s : ℕ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  (-log x - s j) / (s (j + 1) - s j)

private def atom (n : ℕ) (s : ℕ → ℝ) (i j : ℕ) (x : ℝ) : ℝ :=
  if n ≤ j then if i = n + 1 then 1 else 0
  else (if i = j then 1 - blend s j x else 0) +
       (if i = j + 1 then blend s j x else 0)

private def mass (n : ℕ) (s : ℕ → ℝ) (i : ℕ) (x : ℝ) := atom n s i (cell n s x) x

private lemma measurable_mass (n : ℕ) (s : ℕ → ℝ) (i : ℕ) : Measurable (mass n s i) := by
  classical
  refine Measurable.find (f := atom n s i) (p := stop n s) ?_ ?_ (stop_exists n s)
  · intro j
    have hm : Measurable (blend s j) :=
      (Real.measurable_log.neg.sub_const _).div_const _
    unfold atom
    by_cases h : n ≤ j
    · simp only [ite_eq_left h]
      exact measurable_const
    simp only [ite_eq_right h]
    have measurableSet_const (p : Prop) : MeasurableSet {_x : ℝ | p} := by
      by_cases hp : p <;> simp [hp]
    exact Measurable.add
      (Measurable.ite (measurableSet_const _) (measurable_const.sub hm) measurable_const)
      (Measurable.ite (measurableSet_const _) hm measurable_const)
  · intro j
    by_cases h : n ≤ j
    · simp [stop, h]
    simp only [stop, h, or_false]
    exact measurableSet_Ici

private lemma cell_spec {n : ℕ} {s : ℕ → ℝ} {x : ℝ} (hx : x ≤ exp (-s 0)) :
    cell n s x ≤ n ∧ x ≤ exp (-s (cell n s x)) ∧ stop n s (cell n s x) x := by
  classical
  refine ⟨Nat.find_min' (stop_exists n s x) (m := n) (Or.inr le_rfl), ?_,
    Nat.find_spec (stop_exists n s x)⟩
  match he : cell n s x with
  | 0 => exact hx
  | j + 1 =>
    have hj : j < cell n s x := by omega
    exact (lt_of_not_ge fun h => Nat.find_min (stop_exists n s x) hj (Or.inl h)).le

private lemma mass_cell {n : ℕ} {s : ℕ → ℝ} {x : ℝ} {j : ℕ}
    (hj : j < n) (he : cell n s x = j) (f : ℕ → ℝ) :
    ∑ i ∈ range (n + 2), mass n s i x * f i =
      (1 - blend s j x) * f j + blend s j x * f (j + 1) := by
  have hj₁ : j ∈ range (n + 2) := mem_range.mpr (by omega)
  have hj₂ : j + 1 ∈ range (n + 2) := mem_range.mpr (by omega)
  simp only [mass, he, atom, ite_eq_right (not_le.mpr hj), add_mul, ite_mul, zero_mul, sum_add_distrib]
  simp [hj₁, hj₂]

private lemma mass_tail {n : ℕ} {s : ℕ → ℝ} {x : ℝ}
    (he : cell n s x = n) (f : ℕ → ℝ) :
    ∑ i ∈ range (n + 2), mass n s i x * f i = f (n + 1) := by
  simp [mass, he, atom, ite_mul]

private lemma blend_spec {s : ℕ → ℝ} {j : ℕ} {x : ℝ}
    (hs : s j < s (j + 1)) (hlo : exp (-s (j + 1)) ≤ x) (hhi : x ≤ exp (-s j)) :
    blend s j x ∈ Icc (0 : ℝ) 1 ∧
    (1 - blend s j x) * s j + blend s j x * s (j + 1) = -log x := by
  have hx := lt_of_lt_of_le (exp_pos _) hlo
  have hd := sub_pos.mpr hs
  have hl := (Real.log_le_iff_le_exp hx).2 hhi
  have hr := (Real.le_log_iff_exp_le hx).2 hlo
  unfold blend
  refine ⟨⟨div_nonneg (by linarith) hd.le, (div_le_one hd).mpr (by linarith)⟩, ?_⟩
  field_simp
  ring

private lemma mass_simplex {n : ℕ} {s : ℕ → ℝ} {x : ℝ}
    (hs : ∀ j < n, s j < s (j + 1)) (hx : x ≤ exp (-s 0)) :
    (∀ i, 0 ≤ mass n s i x) ∧ ∑ i ∈ range (n + 2), mass n s i x = 1 := by
  obtain ⟨hj, hhi, hstop⟩ := cell_spec (n := n) hx
  rcases hj.eq_or_lt with he | hlt
  · refine ⟨fun i => ?_, ?_⟩
    · simp [mass, he, atom]
      exact ite_nonneg zero_le_one le_rfl
    simpa using mass_tail he (fun _ => 1)
  · have hb := (blend_spec (hs _ hlt) (hstop.resolve_right (not_le.mpr hlt)) hhi).1
    refine ⟨fun i => ?_, ?_⟩
    · simp only [mass, atom, ite_eq_right (not_le.mpr hlt)]
      exact add_nonneg (ite_nonneg (sub_nonneg.mpr hb.2) le_rfl) (ite_nonneg hb.1 le_rfl)
    simpa using mass_cell hlt rfl (fun _ => 1)

private lemma mass_error {n : ℕ} {s : ℕ → ℝ} {x d : ℝ}
    (hs : ∀ j < n, s j < s (j + 1) ∧ s (j + 1) - s j ≤ d)
    (hx : x ∈ Icc 0 (exp (-s 0))) (k : ℝ) (hk : 0 ≤ k) :
    |(1 - exp (-(k * x))) - ∑ i ∈ range (n + 2),
      mass n s i x * (if i = n + 1 then 0 else 1 - exp (-(k * exp (-s i))))| ≤
      max (((2 + √5) * exp (-((3 + √5) / 2))) / 8 * d ^ 2) (1 - exp (-(k * exp (-s n)))) := by
  obtain ⟨hj, hhi, hstop⟩ := cell_spec (n := n) hx.2
  rcases hj.eq_or_lt with he | hlt
  · rw [mass_tail he, ite_eq_left rfl, sub_zero, abs_of_nonneg (sub_nonneg.mpr
      (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hk hx.1))))]
    rw [he] at hhi
    exact le_max_of_le_right (sub_le_sub_left
      (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hhi hk))) _)
  · let j := cell n s x
    obtain ⟨hstrict, hgap⟩ := hs j hlt
    have hlo := hstop.resolve_right (not_le.mpr hlt)
    obtain ⟨hb, hcoord⟩ := blend_spec hstrict hlo hhi
    have hcell := log_cell hk (s j) (s (j + 1)) (blend s j x) hb
    rw [hcoord, neg_neg, exp_log (lt_of_lt_of_le (exp_pos _) hlo)] at hcell
    rw [mass_cell hlt rfl, ite_eq_right (show cell n s x ≠ n + 1 by omega),
      ite_eq_right (show cell n s x + 1 ≠ n + 1 by omega)]
    apply le_max_of_le_left
    exact hcell.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr hstrict.le) hgap 2) (by positivity))

private lemma mass_integrable {n : ℕ} {s : ℕ → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hs : ∀ j < n, s j < s (j + 1)) (hx : ∀ᵐ x ∂μ, x ∈ Icc 0 (exp (-s 0)))
    (i : ℕ) (hi : i ∈ range (n + 2)) : Integrable (mass n s i) μ := by
  refine (integrable_const (1 : ℝ)).mono' (measurable_mass n s i).aestronglyMeasurable ?_
  filter_upwards [hx] with x h
  obtain ⟨hpos, hsum⟩ := mass_simplex hs h.2
  rw [Real.norm_eq_abs, abs_of_nonneg (hpos i)]
  exact (single_le_sum (f := fun j => mass n s j x) (fun j _ => hpos j) hi).trans_eq hsum

private lemma kernel_integrable {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a k : ℝ} (hx : ∀ᵐ x ∂μ, x ∈ Icc 0 a) (hk : 0 ≤ k) :
    Integrable (fun x => 1 - exp (-(k * x))) μ := by
  have hm : Measurable (fun x : ℝ => 1 - exp (-(k * x))) :=
    measurable_const.sub (measurable_const.mul measurable_id).neg.exp
  refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [hx] with x h
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr
    (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hk h.1))))]
  exact sub_le_self _ (exp_pos _).le

/-- A common projection for every law, independent of the argument k of the kernel. -/
public theorem projection {n : ℕ} {s : ℕ → ℝ} {d : ℝ}
    (hs : ∀ j < n, s j < s (j + 1) ∧ s (j + 1) - s j ≤ d) :
    ∃ w : Measure ℝ → ℕ → ℝ, ∀ μ : Measure ℝ, IsProbabilityMeasure μ →
      (∀ᵐ x ∂μ, x ∈ Icc 0 (exp (-s 0))) →
      (∀ i ∈ range (n + 2), 0 ≤ w μ i) ∧ (∑ i ∈ range (n + 2), w μ i) = 1 ∧
      ∀ k : ℝ, 0 ≤ k →
      |(∫ x, 1 - exp (-(k * x)) ∂μ) - ∑ i ∈ range (n + 2),
        w μ i * (if i = n + 1 then 0 else 1 - exp (-(k * exp (-s i))))| ≤
        max (((2 + √5) * exp (-((3 + √5) / 2))) / 8 * d ^ 2) (1 - exp (-(k * exp (-s n)))) := by
  refine ⟨fun μ i => ∫ x, mass n s i x ∂μ, ?_⟩
  intro μ hμ hx
  have hstrict := fun j hj => (hs j hj).1
  have hint := mass_integrable hstrict hx
  refine ⟨?_, ?_, ?_⟩
  · intro i _
    apply integral_nonneg_of_ae
    filter_upwards [hx] with x h using (mass_simplex hstrict h.2).1 i
  · rw [← integral_finsetSum _ hint]
    calc
      _ = ∫ _ : ℝ, (1 : ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hx] with x h using (mass_simplex hstrict h.2).2
      _ = 1 := by simp
  · intro k hk
    let f := fun i => if i = n + 1 then 0 else 1 - exp (-(k * exp (-s i)))
    have hfi (i : ℕ) (hi : i ∈ range (n + 2)) :
        Integrable (fun x => mass n s i x * f i) μ := (hint i hi).mul_const _
    have he : (∑ i ∈ range (n + 2), (∫ x, mass n s i x ∂μ) * f i) =
        ∫ x, ∑ i ∈ range (n + 2), mass n s i x * f i ∂μ := by
      rw [integral_finsetSum _ hfi]
      simp only [integral_mul_const]
    rw [he, ← integral_sub (kernel_integrable hx hk) (integrable_finsetSum _ hfi)]
    have hpoint := hx.mono (fun x h => mass_error hs h k hk)
    simp only [← Real.norm_eq_abs] at hpoint ⊢
    simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hpoint

end HDXCone.LogGrid
