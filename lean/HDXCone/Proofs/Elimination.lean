-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HDXCone.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Fourier–Motzkin elimination for finite systems. At each step we keep a finite
family of nonnegative row combinations. They annihilate the eliminated columns,
and their signs on any right-hand side characterize feasibility on those columns.
-/

open Finset
namespace HDXCone
noncomputable section

private lemma scalar_step {ι : Type} (T : Finset ι) (a b : ι → ℝ)
    (hz : ∀ i ∈ T, a i = 0 → 0 ≤ b i)
    (hp : ∀ i ∈ T, ∀ j ∈ T, a i < 0 → 0 < a j → 0 ≤ a j * b i - a i * b j) :
    ∃ t : ℝ, ∀ i ∈ T, a i * t ≤ b i := by
  classical
  have hpair (i) (hi : i ∈ T) (j) (hj : j ∈ T) (h₁ : a i < 0) (h₂ : 0 < a j) :
      b i / a i ≤ b j / a j := by
    rw [div_le_iff_of_neg h₁, div_mul_eq_mul_div, div_le_iff₀ h₂]
    linarith only [hp i hi j hj h₁ h₂]
  suffices ∃ t : ℝ, (∀ i ∈ T, a i < 0 → b i / a i ≤ t) ∧
      (∀ i ∈ T, 0 < a i → t ≤ b i / a i) by
    obtain ⟨t, ht₁, ht₂⟩ := this
    refine ⟨t, fun i hi => ?_⟩
    rw [mul_comm]
    rcases lt_trichotomy (a i) 0 with h | h | h
    · exact (div_le_iff_of_neg h).mp (ht₁ i hi h)
    · simpa [h] using hz i hi h
    · exact (le_div_iff₀ h).mp (ht₂ i hi h)
  by_cases hl : (T.filter (fun i => a i < 0)).Nonempty
  · obtain ⟨i, hi, hm⟩ := exists_max_image _ (fun i => b i / a i) hl
    obtain ⟨hiT, hneg⟩ := mem_filter.mp hi
    exact ⟨b i / a i, fun j hj h => hm j (mem_filter.mpr ⟨hj, h⟩),
      fun j hj h => hpair i hiT j hj hneg h⟩
  have hn : ∀ i ∈ T, ¬a i < 0 := fun i hi h => hl ⟨i, mem_filter.mpr ⟨hi, h⟩⟩
  by_cases hu : (T.filter (fun i => 0 < a i)).Nonempty
  · obtain ⟨i, _, hm⟩ := exists_min_image _ (fun i => b i / a i) hu
    exact ⟨b i / a i, fun j hj h => (hn j hj h).elim,
      fun j hj h => hm j (mem_filter.mpr ⟨hj, h⟩)⟩
  exact ⟨0, fun j hj h => (hn j hj h).elim,
    fun j hj h => (hu ⟨j, mem_filter.mpr ⟨hj, h⟩⟩).elim⟩

section
variable {J V : Type} [Fintype J]

private def form (y b : J → ℝ) : ℝ := ∑ j, y j * b j

private def combine (c y z : J → ℝ) (j : J) : ℝ :=
  form z c * y j - form y c * z j

private lemma form_combine (c y z b : J → ℝ) :
    form (combine c y z) b = form z c * form y b - form y c * form z b := by
  simp only [form, combine, sub_mul, sum_sub_distrib, mul_sum, mul_assoc]

private lemma eliminate (a : J → V → ℝ) (s : Finset V) :
    ∃ T : Finset (J → ℝ),
      (∀ y ∈ T, (∀ j, 0 ≤ y j) ∧ ∀ v ∈ s, form y (fun j => a j v) = 0) ∧
      ∀ b : J → ℝ, (∀ y ∈ T, 0 ≤ form y b) →
        ∃ x : V → ℝ, ∀ j, ∑ v ∈ s, a j v * x v ≤ b j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let e (i j : J) : ℝ := if i = j then 1 else 0
    refine ⟨univ.image e, ?_, ?_⟩
    · intro y hy
      obtain ⟨i, _, rfl⟩ := mem_image.mp hy
      exact ⟨fun j => ite_nonneg zero_le_one le_rfl, fun v hv => (notMem_empty v hv).elim⟩
    · intro b hb
      refine ⟨0, fun j => ?_⟩
      simpa [form, e, ite_mul] using hb (e j) (mem_image_of_mem e (mem_univ j))
  | @insert v s hv ih =>
    obtain ⟨T, hT, hsolve⟩ := ih
    let c := fun j => a j v
    let L := T.filter (fun y => form y c < 0)
    let U := T.filter (fun y => 0 < form y c)
    let T' := T.filter (fun y => form y c = 0) ∪
      (L ×ˢ U).image (fun p => combine c p.1 p.2)
    refine ⟨T', ?_, ?_⟩
    · intro w hw
      rcases mem_union.mp hw with h | h
      · obtain ⟨hy, hzero⟩ := mem_filter.mp h
        refine ⟨(hT _ hy).1, fun u hu => ?_⟩
        rcases mem_insert.mp hu with rfl | hu
        · exact hzero
        exact (hT _ hy).2 u hu
      obtain ⟨⟨y, z⟩, hyz, rfl⟩ := mem_image.mp h
      obtain ⟨hy, hz⟩ := mem_product.mp hyz
      obtain ⟨hyT, hneg⟩ := mem_filter.mp hy
      obtain ⟨hzT, hpos⟩ := mem_filter.mp hz
      refine ⟨fun j => sub_nonneg.mpr (le_trans
        (mul_nonpos_of_nonpos_of_nonneg hneg.le ((hT _ hzT).1 j))
        (mul_nonneg hpos.le ((hT _ hyT).1 j))), ?_⟩
      intro u hu
      rw [form_combine]
      rcases mem_insert.mp hu with rfl | hu
      · change form z c * form y c - form y c * form z c = 0
        ring
      rw [(hT _ hyT).2 u hu, (hT _ hzT).2 u hu, mul_zero, mul_zero, sub_zero]
    · intro b hb
      have hz (y) (hy : y ∈ T) (h0 : form y c = 0) : 0 ≤ form y b :=
        hb y (mem_union_left _ (mem_filter.mpr ⟨hy, h0⟩))
      have hp (y) (hy : y ∈ T) (z) (hz : z ∈ T) (hn : form y c < 0) (hp : 0 < form z c) :
          0 ≤ form z c * form y b - form y c * form z b := by
        rw [← form_combine]
        exact hb _ (mem_union_right _ (mem_image.mpr ⟨(y, z),
          mem_product.mpr ⟨mem_filter.mpr ⟨hy, hn⟩, mem_filter.mpr ⟨hz, hp⟩⟩, rfl⟩))
      obtain ⟨t, ht⟩ := scalar_step T (fun y => form y c) (fun y => form y b) hz hp
      have hred (y) (hy : y ∈ T) : 0 ≤ form y (fun j => b j - c j * t) := by
        have hsub : form y (fun j => b j - c j * t) = form y b - form y c * t := by
          simp only [form, mul_sub, sum_sub_distrib, sum_mul, mul_assoc]
        exact hsub.symm ▸ sub_nonneg.mpr (ht y hy)
      obtain ⟨x, hx⟩ := hsolve _ hred
      refine ⟨Function.update x v t, fun j => ?_⟩
      rw [sum_insert hv, Function.update_self, add_comm, ← le_sub_iff_add_le]
      refine le_trans (le_of_eq (sum_congr rfl ?_)) (hx j)
      intro u hu
      rw [Function.update_of_ne (show u ≠ v from fun h => hv (h ▸ hu))]

end

public theorem farkas_lemma_proof : FarkasLemma := by
  intro J V _ _ a b hn
  obtain ⟨T, hT, hsolve⟩ := eliminate a univ
  by_contra h
  apply hn
  apply hsolve
  intro y hy
  exact le_of_not_gt fun hneg => h
    ⟨y, (hT y hy).1, fun v => (hT y hy).2 v (mem_univ _), hneg⟩

end
end HDXCone
