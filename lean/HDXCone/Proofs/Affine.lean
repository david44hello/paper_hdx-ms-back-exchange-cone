-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HDXCone.Defs
public import HDXCone.Proofs.Elimination
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Farkas certificates for affine inequalities, normalized to constant one. -/

open Finset
namespace HDXCone
namespace Alternative

section
variable {E J : Type} [AddCommGroup E] [Module ℝ E] [Fintype J]

/-- The affine increment of a constraint along a line. -/
@[expose] public def Flat (f : E → ℝ) : Prop :=
  ∀ x y : E, ∀ t : ℝ, f (x + t • y) = f x + (f y - f 0) * t

private lemma eval_sum {V : Type} (f : E → ℝ) (hf : Flat f)
    (u : V → E) (x : V → ℝ) (s : Finset V) :
    f (∑ v ∈ s, x v • u v) = f 0 + ∑ v ∈ s, (f (u v) - f 0) * x v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s hv ih =>
    rw [sum_insert hv, sum_insert hv, add_comm (x v • u v), hf, ih]
    ring

private lemma normalize {V : Type} [Fintype V] (a : J → V → ℝ) (b y : J → ℝ)
    (hy : ∀ j, 0 ≤ y j) (hz : ∀ v, ∑ j, y j * a j v = 0) (hn : ∑ j, y j * b j < 0) :
    ∃ z : J → ℝ, (∀ j, 0 ≤ z j) ∧ ∀ x : V → ℝ,
      ∑ j, z j * ((∑ v, a j v * x v) - b j) = 1 := by
  let m := -(∑ j, y j * b j)
  have hm : 0 < m := neg_pos.mpr hn
  refine ⟨fun j => y j / m, fun j => div_nonneg (hy j) hm.le, ?_⟩
  intro x
  have he : ∑ j, y j * ∑ v, a j v * x v = 0 := by
    simp only [mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul, hz, zero_mul, sum_const_zero]
  simp only [div_mul_eq_mul_div, ← sum_div, mul_sub, sum_sub_distrib, he, ← sub_div, zero_sub]
  exact div_self hm.ne'

public theorem affine_alt [FiniteDimensional ℝ E] (hF : FarkasLemma) (f : J → E → ℝ)
    (hf : ∀ j, Flat (f j)) (hn : ¬ ∃ x, ∀ j, f j x ≤ 0) :
    ∃ z : J → ℝ, (∀ j, 0 ≤ z j) ∧ ∀ x, ∑ j, z j * f j x = 1 := by
  let V := Fin (Module.finrank ℝ E)
  let u := Module.finBasis ℝ E
  let a : J → V → ℝ := fun j v => f j (u v) - f j 0
  let b := fun j => -f j 0
  have hin : ¬ ∃ x : V → ℝ, ∀ j, ∑ v, a j v * x v ≤ b j := by
    rintro ⟨x, hx⟩
    refine hn ⟨∑ v, x v • u v, fun j => ?_⟩
    rw [eval_sum _ (hf j)]
    exact le_neg_iff_add_nonpos_left.mp (hx j)
  obtain ⟨y, hy, hz, hm⟩ := hF J V a b hin
  obtain ⟨z, hp, he⟩ := normalize a b y hy hz hm
  refine ⟨z, hp, fun x => ?_⟩
  refine Eq.trans (sum_congr rfl ?_) (he (u.equivFun x))
  intro j _
  have heval := eval_sum _ (hf j) u (u.equivFun x) univ
  rw [u.sum_equivFun] at heval
  simp only [a, b, sub_neg_eq_add, add_comm _ (f j 0)]
  exact congrArg (z j * ·) heval

end

open scoped ENNReal
public theorem grid_affine {R Pep Row G : Type} [Fintype G]
    (D : Dataset R Pep Row) (node : G → ℝ≥0∞) (x y : R → G → ℝ) (t : ℝ) (ρ : Row) :
    D.gridUptake node (x + t • y) ρ =
      D.gridUptake node x ρ + t * D.gridUptake node y ρ := by
  simp only [Dataset.gridUptake, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    add_mul, sum_add_distrib, mul_sum, mul_assoc]

public theorem grid_zero {R Pep Row G : Type} [Fintype G]
    (D : Dataset R Pep Row) (node : G → ℝ≥0∞) (ρ : Row) :
    D.gridUptake node 0 ρ = 0 := by
  simp [Dataset.gridUptake]

end Alternative
end HDXCone
