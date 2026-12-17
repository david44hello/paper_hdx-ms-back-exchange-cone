-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HDXCone.Defs
public import HDXCone.Proofs.Single
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! The coupled alternative. Equality rows are active only outside the shell.
The two recovery inequalities are active only in the matched case. -/

open Finset
open scoped ENNReal Classical
namespace HDXCone
open HDXCone.Alternative
noncomputable section
namespace Coupled

private abbrev PairPoint (R Pep G : Type) :=
  (R → G → ℝ) × (R → G → ℝ) × (Pep → ℝ) × (Pep → ℝ)

private abbrev Extras (R Pep G : Type) := ((R × G) ⊕ (R × G)) ⊕ (Pep ⊕ Pep)

variable {R Pep G : Type} (S : Set R) (lc : Option ℝ)

private def mask (i : R) : ℝ := if i ∈ S then 0 else 1
private def active : ℝ := if lc = none then 0 else 1

private def extra : Extras R Pep G → PairPoint R Pep G → ℝ :=
  Sum.elim (Sum.elim
    (fun ig x => mask S ig.1 * (x.2.1 ig.1 ig.2 - x.1 ig.1 ig.2))
    (fun ig x => -(mask S ig.1 * (x.2.1 ig.1 ig.2 - x.1 ig.1 ig.2))))
    (Sum.elim
      (fun p x => active lc * (x.2.2.2 p - x.2.2.1 p - lc.getD 0 * x.2.2.1 p))
      (fun p x => active lc * (x.2.2.1 p - x.2.2.2 p - lc.getD 0 * x.2.2.1 p)))

private lemma extra_flat (j : Extras R Pep G) : Flat (extra S lc j) := by
  intro x y t
  rcases j with (ig | ig) | (p | p) <;>
    simp only [extra, Sum.elim_inl, Sum.elim_inr, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, Prod.fst_zero, Prod.snd_zero, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply] <;> ring

private lemma extra_valid (x : PairPoint R Pep G) (h : ∀ j, extra S lc j x ≤ 0) :
    (∀ i, i ∉ S → x.2.1 i = x.1 i) ∧ Coupling lc x.2.2.1 x.2.2.2 := by
  simp only [Extras, Sum.forall, Prod.forall, extra, Sum.elim_inl, Sum.elim_inr] at h
  constructor
  · intro i hi
    funext g
    have hp := h.1.1 i g
    have hm := h.1.2 i g
    simp only [mask, ite_eq_right hi, one_mul] at hp hm
    exact sub_eq_zero.mp (le_antisymm hp (neg_nonpos.mp hm))
  · cases lc with
    | none => trivial
    | some d =>
      intro p
      have hp := h.2.1 p
      have hm := h.2.2 p
      simp [active] at hp hm
      exact abs_le.mpr ⟨by linarith, by linarith⟩

variable [Fintype R] [Fintype Pep] [Fintype G]

private lemma extra_sum (y : Extras R Pep G → ℝ) (x : PairPoint R Pep G) :
    (∑ j, y j * extra S lc j x) =
      (∑ i, ∑ g, ((y (.inl (.inl (i, g))) - y (.inl (.inr (i, g)))) * mask S i) *
        (x.2.1 i g - x.1 i g)) +
      (∑ p, (y (.inr (.inl p)) * active lc) *
        (x.2.2.2 p - x.2.2.1 p - lc.getD 0 * x.2.2.1 p)) +
      (∑ p, (y (.inr (.inr p)) * active lc) *
        (x.2.2.1 p - x.2.2.2 p - lc.getD 0 * x.2.2.1 p)) := by
  simp only [Extras, Fintype.sum_sum_type, Fintype.sum_prod_type, extra, Sum.elim_inl,
    Sum.elim_inr, mul_neg, sum_neg_distrib, sub_mul, sum_sub_distrib, mul_assoc]
  abel

private lemma extra_bound (lam : R → G → ℝ) (cUp cLo : Pep → ℝ)
    (hlam : ∀ i, i ∈ S → ∀ g, lam i g = 0)
    (hp : ∀ p, 0 ≤ cUp p ∧ 0 ≤ cLo p)
    (h0 : lc = none → ∀ p, cUp p = 0 ∧ cLo p = 0)
    (x : PairPoint R Pep G) (hs : ∀ i, i ∉ S → x.2.1 i = x.1 i)
    (hc : Coupling lc x.2.2.1 x.2.2.2) :
    (∑ i, ∑ g, lam i g * (x.2.1 i g - x.1 i g)) +
      (∑ p, cUp p * (x.2.2.2 p - x.2.2.1 p - lc.getD 0 * x.2.2.1 p)) +
      (∑ p, cLo p * (x.2.2.1 p - x.2.2.2 p - lc.getD 0 * x.2.2.1 p)) ≤ 0 := by
  have he : (∑ i, ∑ g, lam i g * (x.2.1 i g - x.1 i g)) = 0 := by
    refine sum_eq_zero fun i _ => sum_eq_zero fun g _ => ?_
    by_cases h : i ∈ S
    · rw [hlam i h g, zero_mul]
    rw [hs i h, sub_self, mul_zero]
  rw [he, zero_add]
  cases lc with
  | none => simp [(fun p => (h0 rfl p).1), (fun p => (h0 rfl p).2)]
  | some d =>
    apply add_nonpos
    · exact sum_nonpos fun p _ => mul_nonpos_of_nonneg_of_nonpos (hp p).1
        (sub_nonpos.mpr (abs_le.mp (hc p)).2)
    · refine sum_nonpos fun p _ => mul_nonpos_of_nonneg_of_nonpos (hp p).2 ?_
      change x.2.2.1 p - x.2.2.2 p - d * x.2.2.1 p ≤ 0
      linarith only [(abs_le.mp (hc p)).1]

end Coupled

open HDXCone.Coupled

section
variable {R Pep Gt : Type} [Fintype R] [Fintype Pep] [Fintype Gt]

set_option maxHeartbeats 800000 in
public theorem theorem_2_farkas_given_proof (hF : FarkasLemma) {Row₀ Row₁ : Type} [Fintype Row₀] [Fintype Row₁]
    (D₀ : Dataset R Pep Row₀) (D₁ : Dataset R Pep Row₁) (S : Set R) (node : Gt → ℝ≥0∞)
    (βmin βmax : ℝ) (δLC : Option ℝ) (z : ℝ) (δ₀ : Row₀ → ℝ) (δ₁ : Row₁ → ℝ) :
    localNullGrid D₀ D₁ S node βmin βmax δLC z δ₀ δ₁ = ∅ ↔
      FarkasCertificate2 D₀ D₁ S node βmin βmax δLC z δ₀ δ₁ := by
  constructor
  · intro hem
    let J₀ := Index R Pep Row₀ Gt
    let J₁ := Index R Pep Row₁ Gt
    let C := Extras R Pep Gt
    let lo : Pep → ℝ := fun _ => βmin
    let hi : Pep → ℝ := fun _ => βmax
    let r₀ := rows D₀ node lo hi z δ₀
    let r₁ := rows D₁ node lo hi z δ₁
    let π₀ := fun x : PairPoint R Pep Gt => (x.1, x.2.2.1)
    let π₁ := fun x : PairPoint R Pep Gt => (x.2.1, x.2.2.2)
    let f : J₀ ⊕ J₁ ⊕ C → PairPoint R Pep Gt → ℝ :=
      Sum.elim (fun j x => r₀ j (π₀ x)) (Sum.elim (fun j x => r₁ j (π₁ x)) (extra S δLC))
    have hf : ∀ j, Flat (f j) := by
      rintro (j | j | j) x y t
      · exact rows_flat D₀ node lo hi z δ₀ j (π₀ x) (π₀ y) t
      · exact rows_flat D₁ node lo hi z δ₁ j (π₁ x) (π₁ y) t
      · exact extra_flat S δLC j x y t
    have hn : ¬ ∃ x, ∀ j, f j x ≤ 0 := by
      rintro ⟨x, hx⟩
      obtain ⟨⟨hw₀, hb₀⟩, he₀⟩ := (rows_iff D₀ node lo hi z δ₀ (π₀ x)).mp
        (fun j => hx (.inl j))
      obtain ⟨⟨hw₁, hb₁⟩, he₁⟩ := (rows_iff D₁ node lo hi z δ₁ (π₁ x)).mp
        (fun j => hx (.inr (.inl j)))
      obtain ⟨hs, hc⟩ := extra_valid S δLC x (fun j => hx (.inr (.inr j)))
      exact Set.eq_empty_iff_forall_notMem.mp hem x ⟨hw₀, hw₁, hs, hb₀, hb₁, hc, he₀, he₁⟩
    obtain ⟨y, hy, he⟩ := affine_alt hF f hf hn
    let y₀ := fun j : J₀ => y (.inl j)
    let y₁ := fun j : J₁ => y (.inr (.inl j))
    let c := fun j : C => y (.inr (.inr j))
    have hp₀ (j : J₀) : 0 ≤ y₀ j := hy _
    have hp₁ (j : J₁) : 0 ≤ y₁ j := hy _
    have hpc (j : C) : 0 ≤ c j * active δLC :=
      mul_nonneg (hy _) (ite_nonneg le_rfl zero_le_one)
    refine ⟨fun ρ => y₀ (.inl (.inl ρ)), fun ρ => y₀ (.inl (.inr ρ)),
      fun ρ => y₁ (.inl (.inl ρ)), fun ρ => y₁ (.inl (.inr ρ)),
      fun i g => y₀ (.inr (.inl (i,g))), fun i g => y₁ (.inr (.inl (i,g))),
      fun i => y₀ (.inr (.inr (.inl (.inl i)))) - y₀ (.inr (.inr (.inl (.inr i)))),
      fun i => y₁ (.inr (.inr (.inl (.inl i)))) - y₁ (.inr (.inr (.inl (.inr i)))),
      fun i g => (c (.inl (.inl (i,g))) - c (.inl (.inr (i,g)))) * mask S i,
      fun p => y₀ (.inr (.inr (.inr (.inl p)))), fun p => y₀ (.inr (.inr (.inr (.inr p)))),
      fun p => y₁ (.inr (.inr (.inr (.inl p)))), fun p => y₁ (.inr (.inr (.inr (.inr p)))),
      fun p => c (.inr (.inl p)) * active δLC, fun p => c (.inr (.inr p)) * active δLC,
      fun _ => ⟨hp₀ _, hp₀ _⟩, fun _ => ⟨hp₁ _, hp₁ _⟩, fun _ _ => ⟨hp₀ _, hp₁ _⟩,
      fun i hi _ => by simp [mask, hi],
      fun _ => ⟨hp₀ _, hp₀ _, hp₁ _, hp₁ _, hpc _, hpc _⟩,
      fun h _ => by simp [active, h], ?_⟩
    intro x
    have h := he x
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type (α₁ := J₁) (α₂ := C)] at h
    change (∑ j, y₀ j * r₀ j (π₀ x)) +
      ((∑ j, y₁ j * r₁ j (π₁ x)) + (∑ j, c j * extra S δLC j x)) = 1 at h
    unfold r₀ r₁ at h
    rw [rows_sum, rows_sum, extra_sum] at h
    dsimp only [π₀, π₁, lo, hi] at h
    dsimp only
    exact Eq.trans (by ac_rfl) h
  · rintro ⟨u₀, l₀, u₁, l₁, y₀, y₁, ν₀, ν₁, lam, a₀, b₀, a₁, b₁, cUp, cLo,
        hr₀, hr₁, hw, hlau, hb, hc, he⟩
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨hw₀, hw₁, hs, hbox₀, hbox₁, hcouple, hfit₀, hfit₁⟩ := hx
    have h₀ := state_bound D₀ node (fun _ => βmin) (fun _ => βmax) z δ₀ u₀ l₀ y₀ ν₀ a₀ b₀
      (fun ρ => (hr₀ ρ).1) (fun ρ => (hr₀ ρ).2) (fun i g => (hw i g).1)
      (fun p => (hb p).1) (fun p => (hb p).2.1)
      (x.1, x.2.2.1) ⟨⟨hw₀, hbox₀⟩, hfit₀⟩
    have h₁ := state_bound D₁ node (fun _ => βmin) (fun _ => βmax) z δ₁ u₁ l₁ y₁ ν₁ a₁ b₁
      (fun ρ => (hr₁ ρ).1) (fun ρ => (hr₁ ρ).2) (fun i g => (hw i g).2)
      (fun p => (hb p).2.2.1) (fun p => (hb p).2.2.2.1)
      (x.2.1, x.2.2.2) ⟨⟨hw₁, hbox₁⟩, hfit₁⟩
    have h₂ := extra_bound S δLC lam cUp cLo hlau (fun p => (hb p).2.2.2.2) hc x hs hcouple
    have h := add_nonpos h₀ (add_nonpos h₁ h₂)
    dsimp only at h
    apply (show (0 : ℝ) < 1 from zero_lt_one).not_ge
    rw [← he x]
    exact le_trans (le_of_eq (by ac_rfl)) h

public theorem theorem_2_farkas_proof {Row₀ Row₁ : Type} [Fintype Row₀] [Fintype Row₁]
    (D₀ : Dataset R Pep Row₀) (D₁ : Dataset R Pep Row₁) (S : Set R) (node : Gt → ℝ≥0∞)
    (βmin βmax : ℝ) (δLC : Option ℝ) (z : ℝ) (δ₀ : Row₀ → ℝ) (δ₁ : Row₁ → ℝ) :
    localNullGrid D₀ D₁ S node βmin βmax δLC z δ₀ δ₁ = ∅ ↔
      FarkasCertificate2 D₀ D₁ S node βmin βmax δLC z δ₀ δ₁ := by
  exact theorem_2_farkas_given_proof farkas_lemma_proof D₀ D₁ S node βmin βmax δLC z δ₀ δ₁

end
end
end HDXCone
