-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HDXCone.Defs
public import HDXCone.Proofs.Affine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! The one-state certificate. A free multiplier for a simplex equality is
the difference of the two multipliers for its opposite inequalities. -/

open Finset
open scoped ENNReal
namespace HDXCone
noncomputable section

namespace Alternative

public abbrev Index (R Pep Row G : Type) :=
  (Row ⊕ Row) ⊕ (R × G) ⊕ (R ⊕ R) ⊕ (Pep ⊕ Pep)

public abbrev Point (R Pep G : Type) := (R → G → ℝ) × (Pep → ℝ)

variable {R Pep Row G : Type} [Fintype G]
    (D : Dataset R Pep Row) (node : G → ℝ≥0∞) (lo hi : Pep → ℝ) (z : ℝ) (δ : Row → ℝ)

@[expose] public def rows : Index R Pep Row G → Point R Pep G → ℝ :=
  Sum.elim (Sum.elim
    (fun ρ x => x.2 (D.pep ρ) * D.obs ρ - D.gridUptake node x.1 ρ -
      z * x.2 (D.pep ρ) * D.sig ρ - δ ρ)
    (fun ρ x => -(x.2 (D.pep ρ) * D.obs ρ - D.gridUptake node x.1 ρ) -
      z * x.2 (D.pep ρ) * D.sig ρ - δ ρ))
    (Sum.elim (fun ig x => -x.1 ig.1 ig.2)
      (Sum.elim (Sum.elim
        (fun i x => (∑ g, x.1 i g) - 1)
        (fun i x => -((∑ g, x.1 i g) - 1)))
        (Sum.elim (fun p x => lo p - x.2 p) (fun p x => x.2 p - hi p))))

public theorem rows_flat (j : Index R Pep Row G) : Flat (rows D node lo hi z δ j) := by
  intro x y t
  rcases j with (ρ | ρ) | (ig | ((i | i) | (p | p))) <;>
    simp only [rows, Sum.elim_inl, Sum.elim_inr, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, Prod.fst_zero, Prod.snd_zero, grid_affine,
      grid_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      sum_add_distrib, ← mul_sum, sum_const_zero] <;> ring

public theorem rows_iff (x : Point R Pep G) :
    (∀ j, rows D node lo hi z δ j x ≤ 0) ↔ x ∈ D.feasSet node lo hi z δ := by
  simp only [Index, Sum.forall, Prod.forall, rows, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨⟨hu, hl⟩, hw, ⟨h₁, h₂⟩, hmin, hmax⟩
    refine ⟨⟨fun i => ⟨fun g => neg_nonpos.mp (hw i g), ?_⟩,
      fun p => ⟨sub_nonpos.mp (hmin p), sub_nonpos.mp (hmax p)⟩⟩, fun ρ => ?_⟩
    · exact le_antisymm (sub_nonpos.mp (h₁ i)) (sub_nonneg.mp (neg_nonpos.mp (h₂ i)))
    · exact abs_le.mpr ⟨by linarith only [hl ρ], by linarith only [hu ρ]⟩
  · rintro ⟨⟨hw, hb⟩, he⟩
    exact ⟨⟨fun ρ => by linarith only [(abs_le.mp (he ρ)).2],
      fun ρ => by linarith only [(abs_le.mp (he ρ)).1]⟩,
      fun i g => neg_nonpos.mpr ((hw i).1 g),
      ⟨fun i => by rw [(hw i).2, sub_self], fun i => by rw [(hw i).2, sub_self, neg_zero]⟩,
      fun p => sub_nonpos.mpr (hb p).1, fun p => sub_nonpos.mpr (hb p).2⟩

variable [Fintype R] [Fintype Row] [Fintype Pep]

public theorem rows_sum (y : Index R Pep Row G → ℝ) (x : Point R Pep G) :
    ∑ j, y j * rows D node lo hi z δ j x =
      ∑ ρ, y (.inl (.inl ρ)) * (x.2 (D.pep ρ) * D.obs ρ - D.gridUptake node x.1 ρ -
        z * x.2 (D.pep ρ) * D.sig ρ - δ ρ) +
      ∑ ρ, y (.inl (.inr ρ)) * (-(x.2 (D.pep ρ) * D.obs ρ - D.gridUptake node x.1 ρ) -
        z * x.2 (D.pep ρ) * D.sig ρ - δ ρ) +
      ∑ i, ∑ g, y (.inr (.inl (i,g))) * (-x.1 i g) +
      ∑ i, (y (.inr (.inr (.inl (.inl i)))) - y (.inr (.inr (.inl (.inr i))))) *
        (∑ g, x.1 i g - 1) +
      ∑ p, y (.inr (.inr (.inr (.inl p)))) * (lo p - x.2 p) +
      ∑ p, y (.inr (.inr (.inr (.inr p)))) * (x.2 p - hi p) := by
  simp only [Index, Fintype.sum_sum_type, Fintype.sum_prod_type, rows,
    Sum.elim_inl, Sum.elim_inr, sub_mul, sum_sub_distrib, mul_neg, sum_neg_distrib]
  abel

/-- Sign of each state's contribution to the dual evaluated at a feasible point. -/
public theorem state_bound (u l : Row → ℝ) (y : R → G → ℝ) (ν : R → ℝ) (a b : Pep → ℝ)
    (hu : ∀ ρ, 0 ≤ u ρ) (hl : ∀ ρ, 0 ≤ l ρ) (hy : ∀ i g, 0 ≤ y i g)
    (ha : ∀ p, 0 ≤ a p) (hb : ∀ p, 0 ≤ b p) (x : Point R Pep G)
    (hx : x ∈ D.feasSet node lo hi z δ) :
    ∑ ρ, u ρ * (x.2 (D.pep ρ) * D.obs ρ - D.gridUptake node x.1 ρ -
        z * x.2 (D.pep ρ) * D.sig ρ - δ ρ) +
      ∑ ρ, l ρ * (-(x.2 (D.pep ρ) * D.obs ρ - D.gridUptake node x.1 ρ) -
        z * x.2 (D.pep ρ) * D.sig ρ - δ ρ) +
      ∑ i, ∑ g, y i g * (-x.1 i g) + ∑ i, ν i * (∑ g, x.1 i g - 1) +
      ∑ p, a p * (lo p - x.2 p) + ∑ p, b p * (x.2 p - hi p) ≤ 0 := by
  obtain ⟨⟨hw, hβ⟩, hfit⟩ := hx
  refine add_nonpos (add_nonpos (add_nonpos (add_nonpos (add_nonpos ?_ ?_) ?_) ?_) ?_) ?_
  · exact sum_nonpos fun ρ _ => mul_nonpos_of_nonneg_of_nonpos (hu ρ)
      (by linarith only [(abs_le.mp (hfit ρ)).2])
  · exact sum_nonpos fun ρ _ => mul_nonpos_of_nonneg_of_nonpos (hl ρ)
      (by linarith only [(abs_le.mp (hfit ρ)).1])
  · exact sum_nonpos fun i _ => sum_nonpos fun g _ =>
      mul_nonpos_of_nonneg_of_nonpos (hy i g) (neg_nonpos.mpr ((hw i).1 g))
  · exact sum_nonpos fun i _ => by rw [(hw i).2, sub_self, mul_zero]
  · exact sum_nonpos fun p _ => mul_nonpos_of_nonneg_of_nonpos (ha p) (sub_nonpos.mpr (hβ p).1)
  · exact sum_nonpos fun p _ => mul_nonpos_of_nonneg_of_nonpos (hb p) (sub_nonpos.mpr (hβ p).2)

end Alternative

open HDXCone.Alternative
variable {R Pep Row Gt : Type} [Fintype R] [Fintype Pep] [Fintype Row] [Fintype Gt]

public theorem theorem_1_farkas_given_proof (hF : FarkasLemma) (D : Dataset R Pep Row) (node : Gt → ℝ≥0∞)
    (βmin βmax : Pep → ℝ) (z : ℝ) (δ : Row → ℝ) :
    D.feasSet node βmin βmax z δ = ∅ ↔ FarkasCertificate D node βmin βmax z δ := by
  constructor
  · intro hem
    have hn : ¬ ∃ x, ∀ j, rows D node βmin βmax z δ j x ≤ 0 := by
      rintro ⟨x, hx⟩
      exact Set.eq_empty_iff_forall_notMem.mp hem x ((rows_iff _ _ _ _ _ _ x).mp hx)
    obtain ⟨y, hy, he⟩ := affine_alt hF _ (rows_flat D node βmin βmax z δ) hn
    refine ⟨fun ρ => y (.inl (.inl ρ)), fun ρ => y (.inl (.inr ρ)),
      fun i g => y (.inr (.inl (i, g))),
      fun i => y (.inr (.inr (.inl (.inl i)))) - y (.inr (.inr (.inl (.inr i)))),
      fun p => y (.inr (.inr (.inr (.inl p)))), fun p => y (.inr (.inr (.inr (.inr p)))),
      fun _ => hy _, fun _ => hy _, fun _ _ => hy _, fun _ => hy _, fun _ => hy _, fun x => ?_⟩
    exact (rows_sum D node βmin βmax z δ y x).symm.trans (he x)
  · rintro ⟨u, l, y, ν, a, b, hu, hl, hy, ha, hb, he⟩
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    have hn := state_bound D node βmin βmax z δ u l y ν a b hu hl hy ha hb x hx
    rw [he] at hn
    exact one_pos.not_ge hn

public theorem theorem_1_farkas_proof (D : Dataset R Pep Row) (node : Gt → ℝ≥0∞) (βmin βmax : Pep → ℝ)
    (z : ℝ) (δ : Row → ℝ) :
    D.feasSet node βmin βmax z δ = ∅ ↔ FarkasCertificate D node βmin βmax z δ := by
  exact theorem_1_farkas_given_proof farkas_lemma_proof D node βmin βmax z δ

end
end HDXCone
