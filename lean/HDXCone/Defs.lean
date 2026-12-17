-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Definitions

The objects of Section 2 of the paper: the single-amide uptake kernel `1 - exp(-k t / P)` on
protection factors `P ∈ [P_min, ∞]`, Borel probability measures of protection factors, the
log-spaced grid with its `P = ∞` atom, an HDX-MS dataset (peptides, rows `(p, m)`, observed uptake
and working residual scale), the grid uptake `(A_p w)_m`, the continuous uptake `D_p^true(t_m; μ)`,
the residuals `e_{p,m}` and `r_{p,m}`, the feasible polytope `𝓕_∞(z)` with an optional
right-hand-side slack, the outer slack `δ_grid^outer` of Lemma 2.1, the three `χ²` objectives of
Theorem 1C, the local-shielding null sets of Theorem 2, the log-protection score of Theorem 4A and
the augmented polytope of Theorem 5.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace HDXCone

/-- The single-amide uptake `1 - exp(-k t / P)` at protection factor `P`; the atom `P = ∞`
(an exchange-inert subpopulation, rate `0`) has uptake `0`. -/
noncomputable def kernel (k t : ℝ) (P : ℝ≥0∞) : ℝ :=
  if P = ∞ then 0 else 1 - Real.exp (-(k * t / P.toReal))

/-- `μ` is a Borel probability measure on `[P_min, ∞]` (a measure on `[0, ∞]` with no mass below
`P_min`). -/
def IsProtectionMeasure (Pmin : ℝ) (μ : Measure ℝ≥0∞) : Prop :=
  IsProbabilityMeasure μ ∧ μ (Set.Iio (ENNReal.ofReal Pmin)) = 0

/-- The log-spaced grid `P₁ r^g` (`g = 0, …, G - 1`, i.e. the paper's `P_1 < ⋯ < P_G`) augmented
by the atom `P_{G+1} = ∞` (index `G`). -/
noncomputable def logGrid (P₁ r : ℝ) (G : ℕ) (g : Fin (G + 1)) : ℝ≥0∞ :=
  if (g : ℕ) < G then ENNReal.ofReal (P₁ * r ^ (g : ℕ)) else ∞

/-- The curvature constant `C₂ = (2 + √5) e^{-(3 + √5)/2}` of Lemma 2.1. -/
noncomputable def C₂ : ℝ := (2 + Real.sqrt 5) * Real.exp (-((3 + Real.sqrt 5) / 2))

/-- The interior interpolation error `ε_int = (C₂ / 8) (ln r)²` per unit mass. -/
noncomputable def epsInt (r : ℝ) : ℝ := C₂ / 8 * Real.log r ^ 2

/-- The tail error `ε_tail = 1 - exp(-k t / P_G)`, `P_G = P₁ r^{G-1}` the last finite node. -/
noncomputable def epsTail (P₁ r : ℝ) (G : ℕ) (k t : ℝ) : ℝ :=
  1 - Real.exp (-(k * t / (P₁ * r ^ (G - 1))))

/-- One continuous-labeling HDX-MS dataset: residues `R`, peptides `Pep`, and data rows `Row`,
one row per peptide–timepoint pair `(p, m)`. -/
structure Dataset (R Pep Row : Type*) where
  /-- The exchangeable amide index set `𝓘_p` of each peptide. -/
  amides : Pep → Finset R
  /-- The intrinsic exchange rate `k_i^int` of each residue. -/
  kint : R → ℝ
  /-- The peptide `p` of a row `(p, m)`. -/
  pep : Row → Pep
  /-- The labeling time `t_m` of a row. -/
  time : Row → ℝ
  /-- The observed uptake `D^obs_{p,m}`. -/
  obs : Row → ℝ
  /-- The working residual scale `σ^eff_{p,m}`. -/
  sig : Row → ℝ

namespace Dataset

variable {R Pep Row Gt : Type*} [Fintype Gt]

/-- The grid uptake `(A_p w)_m = ∑_{i ∈ 𝓘_p} ∑_g w_{i,g} (1 - exp(-k_i t_m / P_g))`. -/
noncomputable def gridUptake (D : Dataset R Pep Row) (node : Gt → ℝ≥0∞) (w : R → Gt → ℝ)
    (ρ : Row) : ℝ :=
  ∑ i ∈ D.amides (D.pep ρ), ∑ g, w i g * kernel (D.kint i) (D.time ρ) (node g)

/-- The continuous uptake `D_p^true(t_m; μ) = ∑_{i ∈ 𝓘_p} ∫ (1 - exp(-k_i t_m / P)) dμ_i(P)`,
Eq. (1). -/
noncomputable def trueUptake (D : Dataset R Pep Row) (μ : R → Measure ℝ≥0∞) (ρ : Row) : ℝ :=
  ∑ i ∈ D.amides (D.pep ρ), ∫ P, kernel (D.kint i) (D.time ρ) P ∂(μ i)

/-- The standardized physical residual `e_{p,m} = (D^obs_{p,m} - η_p (A_p w)_m) / σ^eff_{p,m}`
with `η_p = 1 / β_p`. -/
noncomputable def stdResid (D : Dataset R Pep Row) (node : Gt → ℝ≥0∞) (β : Pep → ℝ)
    (w : R → Gt → ℝ) (ρ : Row) : ℝ :=
  (D.obs ρ - (β (D.pep ρ))⁻¹ * D.gridUptake node w ρ) / D.sig ρ

/-- The scaled residual `r_{p,m} = (β_p D^obs_{p,m} - (A_p w)_m) / σ^eff_{p,m}`. -/
noncomputable def scaledResid (D : Dataset R Pep Row) (node : Gt → ℝ≥0∞) (β : Pep → ℝ)
    (w : R → Gt → ℝ) (ρ : Row) : ℝ :=
  (β (D.pep ρ) * D.obs ρ - D.gridUptake node w ρ) / D.sig ρ

/-- The domain `𝓦 × 𝓑`: a simplex weight vector `w_i ∈ Δ` per residue and `β_p` in its box. -/
def domain (βmin βmax : Pep → ℝ) : Set ((R → Gt → ℝ) × (Pep → ℝ)) :=
  {x | (∀ i, x.1 i ∈ stdSimplex ℝ Gt) ∧ ∀ p, x.2 p ∈ Set.Icc (βmin p) (βmax p)}

/-- The feasible polytope `𝓕_∞(z)` of Eq. (3) with right-hand-side slack `δ`:
`|β_p D^obs_{p,m} - (A_p w)_m| ≤ z β_p σ^eff_{p,m} + δ_{p,m}` on `𝓦 × 𝓑`. Slack `δ = 0` is the
finite-grid polytope; `δ = δ_grid^outer` is the continuous-measure outer polytope. -/
def feasSet (D : Dataset R Pep Row) (node : Gt → ℝ≥0∞) (βmin βmax : Pep → ℝ) (z : ℝ)
    (δ : Row → ℝ) : Set ((R → Gt → ℝ) × (Pep → ℝ)) :=
  {x | x ∈ domain βmin βmax ∧
    ∀ ρ, |x.2 (D.pep ρ) * D.obs ρ - D.gridUptake node x.1 ρ| ≤ z * x.2 (D.pep ρ) * D.sig ρ + δ ρ}

/-- The outer discretization slack `δ_grid^outer(p, t_m; G) = ∑_{i ∈ 𝓘_p} max(ε_int, ε_tail)`,
Eq. (1b). -/
noncomputable def outerSlack (D : Dataset R Pep Row) (P₁ r : ℝ) (G : ℕ) (ρ : Row) : ℝ :=
  ∑ i ∈ D.amides (D.pep ρ), max (epsInt r) (epsTail P₁ r G (D.kint i) (D.time ρ))

/-- The rows `(p, m)` of a peptide `p`. -/
def rowsOf [Fintype Row] [DecidableEq Pep] (D : Dataset R Pep Row) (p : Pep) : Finset Row :=
  Finset.univ.filter (fun ρ => D.pep ρ = p)

/-- `χ²_global(β, w) = ∑_p ‖r_p(β_p, w)‖² / β_p²`. -/
noncomputable def chiGlobal [Fintype Row] [Fintype Pep] [DecidableEq Pep]
    (D : Dataset R Pep Row) (node : Gt → ℝ≥0∞) (x : (R → Gt → ℝ) × (Pep → ℝ)) : ℝ :=
  ∑ p, (∑ ρ ∈ D.rowsOf p, D.scaledResid node x.2 x.1 ρ ^ 2) / x.2 p ^ 2

/-- `χ²_persp(β, w) = ∑_p ‖r_p(β_p, w)‖² / (β_{p,max} β_p)`, Eq. (5). -/
noncomputable def chiPersp [Fintype Row] [Fintype Pep] [DecidableEq Pep]
    (D : Dataset R Pep Row) (node : Gt → ℝ≥0∞) (βmax : Pep → ℝ)
    (x : (R → Gt → ℝ) × (Pep → ℝ)) : ℝ :=
  ∑ p, (∑ ρ ∈ D.rowsOf p, D.scaledResid node x.2 x.1 ρ ^ 2) / (βmax p * x.2 p)

/-- The uniform quadratic lower bound `χ²_low(β, w) = ∑_p β_{p,max}^{-2} ‖r_p(β_p, w)‖²`. -/
noncomputable def chiLower [Fintype Row] [Fintype Pep] [DecidableEq Pep]
    (D : Dataset R Pep Row) (node : Gt → ℝ≥0∞) (βmax : Pep → ℝ)
    (x : (R → Gt → ℝ) × (Pep → ℝ)) : ℝ :=
  ∑ p, (∑ ρ ∈ D.rowsOf p, D.scaledResid node x.2 x.1 ρ ^ 2) / βmax p ^ 2

end Dataset

/-- Farkas' lemma (Farkas, 1902), in the form of a theorem of the alternative for a finite system
of linear inequalities in finitely many real variables: if `∑_v a_{j,v} x_v ≤ b_j` (all `j`) has no
solution `x`, then some `y ≥ 0` has `∑_j y_j a_{j,v} = 0` for every `v` and `∑_j y_j b_j < 0`. -/
def FarkasLemma : Prop :=
  ∀ (J V : Type) [Fintype J] [Fintype V] (a : J → V → ℝ) (b : J → ℝ),
    (¬ ∃ x : V → ℝ, ∀ j, ∑ v, a j v * x v ≤ b j) →
      ∃ y : J → ℝ, (∀ j, 0 ≤ y j) ∧ (∀ v, ∑ j, y j * a j v = 0) ∧ ∑ j, y j * b j < 0

section FarkasCert

variable {R Pep Row Gt : Type} [Fintype R] [Fintype Pep] [Fintype Row] [Fintype Gt]

/-- The Farkas dual certificate of Theorem 1 (item 4) for the polytope `𝓕(z)` with slack `δ`:
nonnegative multipliers of the upper and lower residual rows, of `w ≥ 0` and of the box, and free
multipliers of `∑_g w_{i,g} = 1`, whose combination is identically `1`. -/
def FarkasCertificate (D : Dataset R Pep Row) (node : Gt → ℝ≥0∞) (βmin βmax : Pep → ℝ) (z : ℝ)
    (δ : Row → ℝ) : Prop :=
  ∃ (yUp yLo : Row → ℝ) (yW : R → Gt → ℝ) (ν : R → ℝ) (yMin yMax : Pep → ℝ),
    (∀ ρ, 0 ≤ yUp ρ) ∧ (∀ ρ, 0 ≤ yLo ρ) ∧ (∀ i g, 0 ≤ yW i g) ∧ (∀ p, 0 ≤ yMin p) ∧
    (∀ p, 0 ≤ yMax p) ∧
    ∀ x : (R → Gt → ℝ) × (Pep → ℝ),
      ∑ ρ, yUp ρ * (x.2 (D.pep ρ) * D.obs ρ - D.gridUptake node x.1 ρ -
          z * x.2 (D.pep ρ) * D.sig ρ - δ ρ) +
        ∑ ρ, yLo ρ * (-(x.2 (D.pep ρ) * D.obs ρ - D.gridUptake node x.1 ρ) -
          z * x.2 (D.pep ρ) * D.sig ρ - δ ρ) +
        ∑ i, ∑ g, yW i g * (-x.1 i g) + ∑ i, ν i * (∑ g, x.1 i g - 1) +
        ∑ p, yMin p * (βmin p - x.2 p) + ∑ p, yMax p * (x.2 p - βmax p) = 1

end FarkasCert

/-- The recovery coupling between the apo (`β⁰`) and holo (`β¹`) recoveries of Theorem 2:
`some δ_LC` is matched-LC (`|β¹_p - β⁰_p| ≤ δ_LC β⁰_p`), `none` is completely independent. -/
def Coupling {Pep : Type*} (δLC : Option ℝ) (β₀ β₁ : Pep → ℝ) : Prop :=
  match δLC with
  | none => True
  | some δ => ∀ p, |β₁ p - β₀ p| ≤ δ * β₀ p

section TwoState

variable {R Pep Row₀ Row₁ Gt : Type*} [Fintype Gt]

/-- The continuous local-shielding null `𝓚_local(S)` of Theorem 2 at tolerance `z`: apo and holo
protection measures in `𝓟([P_min, ∞])` that agree off the contact shell `S` (Eq. (7)), recoveries in
`[β_min, β_max]` under the coupling, and both datasets within `z` standardized units. -/
def localNullContinuous (D₀ : Dataset R Pep Row₀) (D₁ : Dataset R Pep Row₁) (S : Set R)
    (Pmin βmin βmax : ℝ) (δLC : Option ℝ) (z : ℝ) : Prop :=
  ∃ (μ₀ μ₁ : R → Measure ℝ≥0∞) (β₀ β₁ : Pep → ℝ),
    (∀ i, IsProtectionMeasure Pmin (μ₀ i)) ∧ (∀ i, IsProtectionMeasure Pmin (μ₁ i)) ∧
    (∀ i, i ∉ S → μ₁ i = μ₀ i) ∧
    (∀ p, β₀ p ∈ Set.Icc βmin βmax) ∧ (∀ p, β₁ p ∈ Set.Icc βmin βmax) ∧ Coupling δLC β₀ β₁ ∧
    (∀ ρ, |β₀ (D₀.pep ρ) * D₀.obs ρ - D₀.trueUptake μ₀ ρ| ≤ z * β₀ (D₀.pep ρ) * D₀.sig ρ) ∧
    (∀ ρ, |β₁ (D₁.pep ρ) * D₁.obs ρ - D₁.trueUptake μ₁ ρ| ≤ z * β₁ (D₁.pep ρ) * D₁.sig ρ)

/-- The grid polytope `𝓚_local(S; z)` of Theorem 2 on grid `node`, with slacks `δ₀`, `δ₁`
(`δ = δ_grid^outer`: the continuous-measure outer polytope `𝓚^outer_local`). Points are
`(w⁰, w¹, β⁰, β¹)`. -/
def localNullGrid (D₀ : Dataset R Pep Row₀) (D₁ : Dataset R Pep Row₁) (S : Set R)
    (node : Gt → ℝ≥0∞) (βmin βmax : ℝ) (δLC : Option ℝ) (z : ℝ) (δ₀ : Row₀ → ℝ)
    (δ₁ : Row₁ → ℝ) : Set ((R → Gt → ℝ) × (R → Gt → ℝ) × (Pep → ℝ) × (Pep → ℝ)) :=
  {x | (∀ i, x.1 i ∈ stdSimplex ℝ Gt) ∧ (∀ i, x.2.1 i ∈ stdSimplex ℝ Gt) ∧
    (∀ i, i ∉ S → x.2.1 i = x.1 i) ∧
    (∀ p, x.2.2.1 p ∈ Set.Icc βmin βmax) ∧ (∀ p, x.2.2.2 p ∈ Set.Icc βmin βmax) ∧
    Coupling δLC x.2.2.1 x.2.2.2 ∧
    (∀ ρ, |x.2.2.1 (D₀.pep ρ) * D₀.obs ρ - D₀.gridUptake node x.1 ρ| ≤
      z * x.2.2.1 (D₀.pep ρ) * D₀.sig ρ + δ₀ ρ) ∧
    (∀ ρ, |x.2.2.2 (D₁.pep ρ) * D₁.obs ρ - D₁.gridUptake node x.2.1 ρ| ≤
      z * x.2.2.2 (D₁.pep ρ) * D₁.sig ρ + δ₁ ρ)}

/-- The Farkas dual certificate of Theorem 2 for the two-state grid polytope `𝓚_local(S; z)` with
slacks `δ₀`, `δ₁`: nonnegative multipliers of the residual rows of both states, of `w ≥ 0`, of both
boxes and (matched-LC only) of the two coupling inequalities; free multipliers of the simplex sums
and of the off-shell equalities `w¹_{i,g} = w⁰_{i,g}` (`i ∉ S`); the combination is identically `1`. -/
def FarkasCertificate2 [Fintype R] [Fintype Pep] [Fintype Row₀] [Fintype Row₁]
    (D₀ : Dataset R Pep Row₀) (D₁ : Dataset R Pep Row₁) (S : Set R) (node : Gt → ℝ≥0∞)
    (βmin βmax : ℝ) (δLC : Option ℝ) (z : ℝ) (δ₀ : Row₀ → ℝ) (δ₁ : Row₁ → ℝ) : Prop :=
  ∃ (u₀ l₀ : Row₀ → ℝ) (u₁ l₁ : Row₁ → ℝ) (y₀ y₁ : R → Gt → ℝ) (ν₀ ν₁ : R → ℝ)
    (lam : R → Gt → ℝ) (a₀ b₀ a₁ b₁ cUp cLo : Pep → ℝ),
    (∀ ρ, 0 ≤ u₀ ρ ∧ 0 ≤ l₀ ρ) ∧ (∀ ρ, 0 ≤ u₁ ρ ∧ 0 ≤ l₁ ρ) ∧
    (∀ i g, 0 ≤ y₀ i g ∧ 0 ≤ y₁ i g) ∧ (∀ i, i ∈ S → ∀ g, lam i g = 0) ∧
    (∀ p, 0 ≤ a₀ p ∧ 0 ≤ b₀ p ∧ 0 ≤ a₁ p ∧ 0 ≤ b₁ p ∧ 0 ≤ cUp p ∧ 0 ≤ cLo p) ∧
    (δLC = none → ∀ p, cUp p = 0 ∧ cLo p = 0) ∧
    ∀ x : (R → Gt → ℝ) × (R → Gt → ℝ) × (Pep → ℝ) × (Pep → ℝ),
      ∑ ρ, u₀ ρ * (x.2.2.1 (D₀.pep ρ) * D₀.obs ρ - D₀.gridUptake node x.1 ρ -
          z * x.2.2.1 (D₀.pep ρ) * D₀.sig ρ - δ₀ ρ) +
        ∑ ρ, l₀ ρ * (-(x.2.2.1 (D₀.pep ρ) * D₀.obs ρ - D₀.gridUptake node x.1 ρ) -
          z * x.2.2.1 (D₀.pep ρ) * D₀.sig ρ - δ₀ ρ) +
        ∑ ρ, u₁ ρ * (x.2.2.2 (D₁.pep ρ) * D₁.obs ρ - D₁.gridUptake node x.2.1 ρ -
          z * x.2.2.2 (D₁.pep ρ) * D₁.sig ρ - δ₁ ρ) +
        ∑ ρ, l₁ ρ * (-(x.2.2.2 (D₁.pep ρ) * D₁.obs ρ - D₁.gridUptake node x.2.1 ρ) -
          z * x.2.2.2 (D₁.pep ρ) * D₁.sig ρ - δ₁ ρ) +
        ∑ i, ∑ g, y₀ i g * (-x.1 i g) + ∑ i, ∑ g, y₁ i g * (-x.2.1 i g) +
        ∑ i, ν₀ i * (∑ g, x.1 i g - 1) + ∑ i, ν₁ i * (∑ g, x.2.1 i g - 1) +
        ∑ i, ∑ g, lam i g * (x.2.1 i g - x.1 i g) +
        ∑ p, a₀ p * (βmin - x.2.2.1 p) + ∑ p, b₀ p * (x.2.2.1 p - βmax) +
        ∑ p, a₁ p * (βmin - x.2.2.2 p) + ∑ p, b₁ p * (x.2.2.2 p - βmax) +
        ∑ p, cUp p * (x.2.2.2 p - x.2.2.1 p - δLC.getD 0 * x.2.2.1 p) +
        ∑ p, cLo p * (x.2.2.1 p - x.2.2.2 p - δLC.getD 0 * x.2.2.1 p) = 1

end TwoState

/-- The residue log-protection score `⟨ΔG_i^score⟩(w) = RT ∑_g w_{i,g} ln P_g` on a finite grid
`P_g` (Theorem 4A). -/
noncomputable def logProtScore {R Gt : Type*} [Fintype Gt] (Pg : Gt → ℝ) (RT : ℝ)
    (w : R → Gt → ℝ) (i : R) : ℝ :=
  RT * ∑ g, w i g * Real.log (Pg g)

/-- A dataset `D'` on peptides `Pep ⊕ PepAdd` and rows `Row ⊕ RowAdd` is `D` with peptides and
timepoints ADDED (Theorem 5): every existing peptide and row is kept unchanged. Added rows may
belong to existing peptides (new timepoints) or to added peptides. -/
def Dataset.Extends {R Pep PepAdd Row RowAdd : Type*}
    (D' : Dataset R (Pep ⊕ PepAdd) (Row ⊕ RowAdd)) (D : Dataset R Pep Row) : Prop :=
  (∀ p, D'.amides (.inl p) = D.amides p) ∧ D'.kint = D.kint ∧
  (∀ ρ, D'.pep (.inl ρ) = .inl (D.pep ρ)) ∧ (∀ ρ, D'.time (.inl ρ) = D.time ρ) ∧
  (∀ ρ, D'.obs (.inl ρ) = D.obs ρ) ∧ (∀ ρ, D'.sig (.inl ρ) = D.sig ρ)

/-- The augmented polytope `𝓕_∞^new(z)` of Theorem 5: the polytope of the extended dataset `D'`
intersected with additional calibration constraints `Cal` on the existing variables `(w, β_old)`. -/
def augmentedFeasSet {R Pep PepAdd Row RowAdd Gt : Type*} [Fintype Gt]
    (D' : Dataset R (Pep ⊕ PepAdd) (Row ⊕ RowAdd)) (node : Gt → ℝ≥0∞)
    (βmin' βmax' : Pep ⊕ PepAdd → ℝ) (z : ℝ) (Cal : Set ((R → Gt → ℝ) × (Pep → ℝ))) :
    Set ((R → Gt → ℝ) × (Pep ⊕ PepAdd → ℝ)) :=
  {x | x ∈ D'.feasSet node βmin' βmax' z 0 ∧ (x.1, fun p => x.2 (.inl p)) ∈ Cal}

/-- The exchangeable amide set of a peptide spanning residues `[a, b]` with `n_skip = 2`:
`{i ∈ [a + 2, b] : aa_i ≠ Pro}` (Section 2.1). -/
def exchangeable (isPro : ℕ → Bool) (a b : ℕ) : Finset ℕ :=
  (Finset.Icc (a + 2) b).filter (fun i => isPro i = false)

end HDXCone
