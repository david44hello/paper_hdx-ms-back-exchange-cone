-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HDXCone.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Order.Compact
public import HDXCone.Proofs.Grid
public import HDXCone.Proofs.Variance
public import HDXCone.Proofs.ScoresAndDesign
public import HDXCone.Proofs.Coupled
public import HDXCone.Proofs.Elimination
public import HDXCone.Proofs.Single
public import HDXCone.Proofs.Constant
public import HDXCone.Proofs.Linearization

/-!
# The paper's claims

One theorem per claim of Section 2 of the paper (and the mathematical sentences of its text),
named by the paper's numbering. Bodies link to proofs elsewhere.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDXCone

/-! ## Lemma 2.1 -/

/-- Lemma 2.1 (1): `sup_{u>0} |u h'(u)| = e^{-1}` for `h(u) = 1 - e^{-u}`,
`sup_{u>0} |u (1 - u) e^{-u}| = C₂ = (2 + √5) e^{-(3+√5)/2}`, and `C₂ < e^{-1}`; both suprema are
attained. -/
theorem lemma_2_1_constants :
    IsGreatest ((fun u : ℝ => |u * deriv (fun v : ℝ => 1 - Real.exp (-v)) u|) '' Set.Ioi 0)
        (Real.exp (-1)) ∧
      IsGreatest ((fun u : ℝ => |u * (1 - u) * Real.exp (-u)|) '' Set.Ioi 0) C₂ ∧
      C₂ < Real.exp (-1) :=
  lemma_2_1_constants_proof

/-- Lemma 2.1 (1): in the log-protection coordinate `s = ln P`, `ψ(s) = h(κ e^{-s})` (`κ = k t > 0`)
has `ψ''(s) = u (1 - u) e^{-u}` with `u = κ e^{-s}`, and `sup_s |ψ''(s)| = C₂`, attained. -/
theorem lemma_2_1_psi_curvature (κ : ℝ) (hκ : 0 < κ) :
    (∀ s : ℝ, deriv (deriv (fun s : ℝ => 1 - Real.exp (-(κ * Real.exp (-s))))) s =
        κ * Real.exp (-s) * (1 - κ * Real.exp (-s)) * Real.exp (-(κ * Real.exp (-s)))) ∧
      IsGreatest (Set.range fun s : ℝ =>
        |deriv (deriv (fun s : ℝ => 1 - Real.exp (-(κ * Real.exp (-s))))) s|) C₂ :=
  lemma_2_1_psi_curvature_proof κ hκ

/-- Lemma 2.1 (2), one residue: for `G ≥ 2` log-spaced nodes `P₁ r^g` with the `∞` atom, ONE map
`μ ↦ w` (independent of the rate and of the time) sends every Borel probability measure on
`[P₁, ∞]` to a simplex weight vector whose grid uptake is within `max(ε_int, ε_tail)` of the
continuous uptake, for every rate `k > 0` and every time `t > 0`. -/
theorem lemma_2_1_projection (P₁ r : ℝ) (G : ℕ) (hP₁ : 0 < P₁) (hr : 1 < r) (hG : 2 ≤ G) :
    ∃ proj : Measure ℝ≥0∞ → (Fin (G + 1) → ℝ),
      ∀ μ : Measure ℝ≥0∞, IsProtectionMeasure P₁ μ →
        proj μ ∈ stdSimplex ℝ (Fin (G + 1)) ∧
        ∀ k t : ℝ, 0 < k → 0 < t →
          |∫ P, kernel k t P ∂μ - ∑ g, proj μ g * kernel k t (logGrid P₁ r G g)| ≤
            max (epsInt r) (epsTail P₁ r G k t) :=
  lemma_2_1_projection_proof P₁ r G hP₁ hr hG

/-- Lemma 2.1 (2), Eq. (1b): with the same single map `μ ↦ w`, for every dataset, every row
`(p, m)` and every family of Borel probability measures on `[P₁, ∞]`,
`|D_p^true(t_m; μ) - (A_p w)_m| ≤ δ_grid^outer(p, t_m; G)`. -/
theorem lemma_2_1_outer_bound (P₁ r : ℝ) (G : ℕ) (hP₁ : 0 < P₁) (hr : 1 < r) (hG : 2 ≤ G) :
    ∃ proj : Measure ℝ≥0∞ → (Fin (G + 1) → ℝ),
      (∀ μ : Measure ℝ≥0∞, IsProtectionMeasure P₁ μ → proj μ ∈ stdSimplex ℝ (Fin (G + 1))) ∧
      ∀ {R Pep Row : Type} (D : Dataset R Pep Row) (μ : R → Measure ℝ≥0∞),
        (∀ i, IsProtectionMeasure P₁ (μ i)) → (∀ i, 0 < D.kint i) → (∀ ρ, 0 < D.time ρ) →
        ∀ ρ, |D.trueUptake μ ρ - D.gridUptake (logGrid P₁ r G) (fun i => proj (μ i)) ρ| ≤
          D.outerSlack P₁ r G ρ :=
  lemma_2_1_outer_bound_proof P₁ r G hP₁ hr hG

/-- Lemma 2.1, the printed value `C₂ ≈ 0.30900479` (to the eight printed decimals). -/
theorem lemma_2_1_C2_value : |C₂ - 0.30900479| < 5e-9 :=
  lemma_2_1_C2_value_proof

/-! ## Theorem 1 -/

section Theorem1

variable {R Pep Row Gt : Type*} [Fintype Gt]

/-- Theorem 1A, Eq. (3): for `β_p > 0` and `σ^eff > 0`,
`max_{p,m} |e_{p,m}| ≤ z ⟺ |β_p D^obs_{p,m} - (A_p w)_m| ≤ z β_p σ^eff_{p,m}` for all `(p, m)`. -/
theorem theorem_1A_equiv (D : Dataset R Pep Row) (node : Gt → ℝ≥0∞) (β : Pep → ℝ)
    (w : R → Gt → ℝ) (z : ℝ) (hβ : ∀ p, 0 < β p) (hσ : ∀ ρ, 0 < D.sig ρ) :
    (∀ ρ, |D.stdResid node β w ρ| ≤ z) ↔
      ∀ ρ, |β (D.pep ρ) * D.obs ρ - D.gridUptake node w ρ| ≤ z * β (D.pep ρ) * D.sig ρ :=
  theorem_1A_equiv_proof D node β w z hβ hσ

/-- Theorem 1A: for fixed `z` (and any slack `δ`, in particular the outer slack) the feasible set
is a compact convex polytope in `𝓦 × 𝓑`. -/
theorem theorem_1A_polytope [Fintype R] [Fintype Pep] (D : Dataset R Pep Row)
    (node : Gt → ℝ≥0∞) (βmin βmax : Pep → ℝ) (z : ℝ) (δ : Row → ℝ) :
    Convex ℝ (D.feasSet node βmin βmax z δ) ∧ IsCompact (D.feasSet node βmin βmax z δ) :=
  theorem_1A_polytope_proof D node βmin βmax z δ

/-- Theorem 1A: `𝓕_∞(z₁) ⊆ 𝓕_∞(z₂)` for `z₁ ≤ z₂` (here `β_min ≥ 0`, `σ^eff ≥ 0`), for any slack. -/
theorem theorem_1A_mono (D : Dataset R Pep Row) (node : Gt → ℝ≥0∞) (βmin βmax : Pep → ℝ)
    (δ : Row → ℝ) (hβ : ∀ p, 0 ≤ βmin p) (hσ : ∀ ρ, 0 ≤ D.sig ρ) {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    D.feasSet node βmin βmax z₁ δ ⊆ D.feasSet node βmin βmax z₂ δ :=
  theorem_1A_mono_proof D node βmin βmax δ hβ hσ hz

/-- Theorem 1A: bisection on `[0, z_hi]` reaches tolerance `δ` after `⌈log₂(z_hi/δ)⌉` LP solves:
the bracket width after that many halvings is at most `δ`. -/
theorem theorem_1A_bisection (zhi tol : ℝ) (hzhi : 0 < zhi) (htol : 0 < tol) :
    zhi / 2 ^ ⌈Real.logb 2 (zhi / tol)⌉₊ ≤ tol :=
  theorem_1A_bisection_proof zhi tol hzhi htol

/-- Theorem 1A, the continuous-measure outer polytope: there is ONE map `μ ↦ w` such that every
continuous feasible ensemble (Borel probability measures on `[P₁, ∞]` and recoveries in the box with
`|β_p D^obs_{p,m} - D_p^true(t_m; μ)| ≤ z β_p σ^eff_{p,m}`) maps into `𝓕^outer_∞(z)`. -/
theorem theorem_1A_outer [Fintype R] (D : Dataset R Pep Row) (P₁ r : ℝ) (G : ℕ) (hP₁ : 0 < P₁)
    (hr : 1 < r) (hG : 2 ≤ G) (hk : ∀ i, 0 < D.kint i) (ht : ∀ ρ, 0 < D.time ρ)
    (βmin βmax : Pep → ℝ) (z : ℝ) :
    ∃ proj : Measure ℝ≥0∞ → (Fin (G + 1) → ℝ),
      ∀ (μ : R → Measure ℝ≥0∞) (β : Pep → ℝ), (∀ i, IsProtectionMeasure P₁ (μ i)) →
        (∀ p, β p ∈ Set.Icc (βmin p) (βmax p)) →
        (∀ ρ, |β (D.pep ρ) * D.obs ρ - D.trueUptake μ ρ| ≤ z * β (D.pep ρ) * D.sig ρ) →
        ((fun i => proj (μ i)), β) ∈ D.feasSet (logGrid P₁ r G) βmin βmax z (D.outerSlack P₁ r G) :=
  theorem_1A_outer_proof D P₁ r G hP₁ hr hG hk ht βmin βmax z

/-- Theorem 1B, Eq. (4): for `β_p > 0`, `σ^eff > 0`, `ρ_p > 0`,
`χ²_p = ‖e_p‖² ≤ ρ_p² ⟺ ‖r_p(β_p, w)‖ ≤ ρ_p β_p`. -/
theorem theorem_1B_equiv [Fintype Row] [DecidableEq Pep] (D : Dataset R Pep Row)
    (node : Gt → ℝ≥0∞) (β : Pep → ℝ) (w : R → Gt → ℝ) (tol : Pep → ℝ) (hβ : ∀ p, 0 < β p)
    (hσ : ∀ ρ, 0 < D.sig ρ) (htol : ∀ p, 0 < tol p) (p : Pep) :
    (∑ ρ ∈ D.rowsOf p, D.stdResid node β w ρ ^ 2 ≤ tol p ^ 2) ↔
      Real.sqrt (∑ ρ ∈ D.rowsOf p, D.scaledResid node β w ρ ^ 2) ≤ tol p * β p :=
  theorem_1B_equiv_proof D node β w tol hβ hσ htol p

/-- Theorem 1B: each constraint `‖r_p(β_p, w)‖ ≤ ρ_p β_p` is a second-order cone constraint: its
solution set in `(w, β)` is convex; and it is monotone in `ρ_p` (for `β_p ≥ 0`), so minimizing `ρ`
is a one-dimensional bisection. -/
theorem theorem_1B_cone [Fintype Row] [DecidableEq Pep] (D : Dataset R Pep Row)
    (node : Gt → ℝ≥0∞) (p : Pep) (tol : ℝ) :
    Convex ℝ {x : (R → Gt → ℝ) × (Pep → ℝ) |
        Real.sqrt (∑ ρ ∈ D.rowsOf p, D.scaledResid node x.2 x.1 ρ ^ 2) ≤ tol * x.2 p} ∧
      ∀ (x : (R → Gt → ℝ) × (Pep → ℝ)) (tol' : ℝ), 0 ≤ x.2 p → tol ≤ tol' →
        Real.sqrt (∑ ρ ∈ D.rowsOf p, D.scaledResid node x.2 x.1 ρ ^ 2) ≤ tol * x.2 p →
        Real.sqrt (∑ ρ ∈ D.rowsOf p, D.scaledResid node x.2 x.1 ρ ^ 2) ≤ tol' * x.2 p :=
  theorem_1B_cone_proof D node p tol

/-- Theorem 1C: `χ²_global` is NOT jointly convex in general on `𝓑 × 𝓦`: an instance with positive
rates, times and scales, two distinct grid nodes in `[0.5, ∞]` and box `1 ≤ β_min < β_max`. -/
theorem theorem_1C_nonconvex :
    ∃ (D : Dataset (Fin 1) (Fin 1) (Fin 1)) (node : Fin 2 → ℝ≥0∞) (βmin βmax : Fin 1 → ℝ),
      (∀ i, 0 < D.kint i) ∧ (∀ ρ, 0 < D.time ρ) ∧ (∀ ρ, 0 < D.sig ρ) ∧
      Function.Injective node ∧ (∀ g, ENNReal.ofReal (1 / 2) ≤ node g) ∧
      (∀ p, 1 ≤ βmin p ∧ βmin p < βmax p) ∧
      ¬ ConvexOn ℝ (Dataset.domain βmin βmax) (D.chiGlobal node) :=
  theorem_1C_nonconvex_proof

/-- Theorem 1C: for `g(u, β) = u²/β²`, `∂_uu g = 2β⁻²`, `∂_uβ g = -4uβ⁻³`, `∂_ββ g = 6u²β⁻⁴`, and the
Hessian determinant is `-4u²β⁻⁶ < 0` for `u ≠ 0`, `β > 0`. -/
theorem theorem_1C_hessian (u β : ℝ) (hu : u ≠ 0) (hβ : 0 < β) :
    deriv (fun u' : ℝ => deriv (fun u'' : ℝ => u'' ^ 2 / β ^ 2) u') u = 2 / β ^ 2 ∧
      deriv (fun β' : ℝ => deriv (fun u'' : ℝ => u'' ^ 2 / β' ^ 2) u) β = -4 * u / β ^ 3 ∧
      deriv (fun β' : ℝ => deriv (fun β'' : ℝ => u ^ 2 / β'' ^ 2) β') β = 6 * u ^ 2 / β ^ 4 ∧
      2 / β ^ 2 * (6 * u ^ 2 / β ^ 4) - (-4 * u / β ^ 3) ^ 2 = -4 * u ^ 2 / β ^ 6 ∧
      -4 * u ^ 2 / β ^ 6 < 0 :=
  theorem_1C_hessian_proof u β hu hβ

/-- Theorem 1C: on a degenerate slice with `D^obs ≡ 0` the residual does not depend on `β`, and
`β ↦ a² / β²` is convex on `β > 0`. -/
theorem theorem_1C_degenerate_slice (a : ℝ) :
    ConvexOn ℝ (Set.Ioi 0) (fun β : ℝ => a ^ 2 / β ^ 2) :=
  theorem_1C_degenerate_slice_proof a

/-- Theorem 1C: `0 < β ≤ β_max` implies `β⁻² ≥ (β_max β)⁻¹ ≥ β_max⁻²`. -/
theorem theorem_1C_weights (β βmax : ℝ) (hβ : 0 < β) (h : β ≤ βmax) :
    (βmax ^ 2)⁻¹ ≤ (βmax * β)⁻¹ ∧ (βmax * β)⁻¹ ≤ (β ^ 2)⁻¹ :=
  theorem_1C_weights_proof β βmax hβ h

/-- Theorem 1C, Eq. (5): `χ²_persp` is jointly convex on `𝓦 × 𝓑` (for `β_min > 0`), and
`χ²_low ≤ χ²_persp ≤ χ²_global` there. -/
theorem theorem_1C_persp [Fintype Row] [Fintype Pep] [DecidableEq Pep] (D : Dataset R Pep Row)
    (node : Gt → ℝ≥0∞) (βmin βmax : Pep → ℝ) (hβmin : ∀ p, 0 < βmin p) :
    ConvexOn ℝ (Dataset.domain βmin βmax) (D.chiPersp node βmax) ∧
      ∀ x ∈ (Dataset.domain βmin βmax : Set ((R → Gt → ℝ) × (Pep → ℝ))),
        D.chiLower node βmax x ≤ D.chiPersp node βmax x ∧
          D.chiPersp node βmax x ≤ D.chiGlobal node x :=
  theorem_1C_persp_proof D node βmin βmax hβmin

/-- Theorem 1C, Eq. (6): the exact minimum `χ²*_persp` is attained, and for every point
`(β̂, ŵ) ∈ 𝓑 × 𝓦`, `χ̲²* ≤ χ²*_persp ≤ inf χ²_global ≤ χ²_global(β̂, ŵ)`. -/
theorem theorem_1C_sandwich [Fintype R] [Fintype Row] [Fintype Pep] [DecidableEq Pep]
    (D : Dataset R Pep Row) (node : Gt → ℝ≥0∞) (βmin βmax : Pep → ℝ) (hβmin : ∀ p, 0 < βmin p)
    (xhat : (R → Gt → ℝ) × (Pep → ℝ)) (hxhat : xhat ∈ Dataset.domain βmin βmax) :
    (∃ x ∈ (Dataset.domain βmin βmax : Set ((R → Gt → ℝ) × (Pep → ℝ))),
        D.chiPersp node βmax x = sInf (D.chiPersp node βmax '' Dataset.domain βmin βmax)) ∧
      sInf (D.chiLower node βmax '' Dataset.domain βmin βmax) ≤
        sInf (D.chiPersp node βmax '' Dataset.domain βmin βmax) ∧
      sInf (D.chiPersp node βmax '' Dataset.domain βmin βmax) ≤
        sInf (D.chiGlobal node '' Dataset.domain βmin βmax) ∧
      sInf (D.chiGlobal node '' Dataset.domain βmin βmax) ≤ D.chiGlobal node xhat :=
  theorem_1C_sandwich_proof D node βmin βmax hβmin xhat hxhat

end Theorem1

section Farkas

variable {R Pep Row Gt : Type} [Fintype R] [Fintype Pep] [Fintype Row] [Fintype Gt]

/-- Farkas' lemma (Farkas, 1902), the cited result, in the form `FarkasLemma`. -/
theorem farkas_lemma : FarkasLemma :=
  farkas_lemma_proof

/-- Theorem 1 (item 4), given Farkas' lemma: `𝓕(z) = ∅` iff a Farkas dual certificate exists. -/
theorem theorem_1_farkas_given (hF : FarkasLemma) (D : Dataset R Pep Row) (node : Gt → ℝ≥0∞)
    (βmin βmax : Pep → ℝ) (z : ℝ) (δ : Row → ℝ) :
    D.feasSet node βmin βmax z δ = ∅ ↔ FarkasCertificate D node βmin βmax z δ :=
  theorem_1_farkas_given_proof hF D node βmin βmax z δ

/-- Theorem 1 (item 4): `𝓕(z) = ∅` iff a Farkas dual certificate exists. -/
theorem theorem_1_farkas (D : Dataset R Pep Row) (node : Gt → ℝ≥0∞) (βmin βmax : Pep → ℝ)
    (z : ℝ) (δ : Row → ℝ) :
    D.feasSet node βmin βmax z δ = ∅ ↔ FarkasCertificate D node βmin βmax z δ :=
  theorem_1_farkas_proof D node βmin βmax z δ

/-- Theorem 2 (exported LP Farkas certificate), given Farkas' lemma: the two-state grid polytope
`𝓚_local(S; z)` (any slacks, in particular the outer slacks) is empty iff a Farkas dual certificate
of the coupled system exists. -/
theorem theorem_2_farkas_given (hF : FarkasLemma) {Row₀ Row₁ : Type} [Fintype Row₀] [Fintype Row₁]
    (D₀ : Dataset R Pep Row₀) (D₁ : Dataset R Pep Row₁) (S : Set R) (node : Gt → ℝ≥0∞)
    (βmin βmax : ℝ) (δLC : Option ℝ) (z : ℝ) (δ₀ : Row₀ → ℝ) (δ₁ : Row₁ → ℝ) :
    localNullGrid D₀ D₁ S node βmin βmax δLC z δ₀ δ₁ = ∅ ↔
      FarkasCertificate2 D₀ D₁ S node βmin βmax δLC z δ₀ δ₁ :=
  theorem_2_farkas_given_proof hF D₀ D₁ S node βmin βmax δLC z δ₀ δ₁

/-- Theorem 2 (exported LP Farkas certificate): the two-state grid polytope `𝓚_local(S; z)` is empty
iff a Farkas dual certificate of the coupled system exists. -/
theorem theorem_2_farkas {Row₀ Row₁ : Type} [Fintype Row₀] [Fintype Row₁]
    (D₀ : Dataset R Pep Row₀) (D₁ : Dataset R Pep Row₁) (S : Set R) (node : Gt → ℝ≥0∞)
    (βmin βmax : ℝ) (δLC : Option ℝ) (z : ℝ) (δ₀ : Row₀ → ℝ) (δ₁ : Row₁ → ℝ) :
    localNullGrid D₀ D₁ S node βmin βmax δLC z δ₀ δ₁ = ∅ ↔
      FarkasCertificate2 D₀ D₁ S node βmin βmax δLC z δ₀ δ₁ :=
  theorem_2_farkas_proof D₀ D₁ S node βmin βmax δLC z δ₀ δ₁

end Farkas

/-! ## Corollary 1D and the scope of the back-exchange models -/

/-- Corollary 1D: with residue retention `m_i ∈ (0, 1]`, the sub-probability weights
`w̃_i = m_i w_i` make the uptake exact and linear (`∑_i m_i ∑_g w_{i,g} c_{i,g} = ∑_i ∑_g w̃_{i,g} c_{i,g}`,
`w̃ ≥ 0`, `1ᵀw̃_i = m_i`); conversely every `w̃_i ≥ 0` with `1ᵀw̃_i = m_i > 0` is `m_i w_i` for a
simplex `w_i`. -/
theorem corollary_1D_exact {R Gt : Type*} [Fintype Gt] (I : Finset R) (m : R → ℝ)
    (hm : ∀ i, 0 < m i) (c : R → Gt → ℝ) :
    (∀ w : R → Gt → ℝ, (∀ i, w i ∈ stdSimplex ℝ Gt) →
        (∑ i ∈ I, m i * ∑ g, w i g * c i g = ∑ i ∈ I, ∑ g, (m i * w i g) * c i g) ∧
        (∀ i g, 0 ≤ m i * w i g) ∧ ∀ i, ∑ g, m i * w i g = m i) ∧
      ∀ wt : R → Gt → ℝ, (∀ i g, 0 ≤ wt i g) → (∀ i, ∑ g, wt i g = m i) →
        ∃ w : R → Gt → ℝ, (∀ i, w i ∈ stdSimplex ℝ Gt) ∧ ∀ i g, wt i g = m i * w i g :=
  corollary_1D_exact_proof I m hm c

/-- Corollary 1D: on a distal residue (`w¹_i = w⁰_i`, Eq. (7)) with uniform LC drift
`m¹_i / m⁰_i ∈ [1 - δ_LC, 1 + δ_LC]`, the sub-probability weights satisfy
`(1 - δ_LC) w̃⁰_i ≤ w̃¹_i ≤ (1 + δ_LC) w̃⁰_i`. -/
theorem corollary_1D_drift {Gt : Type*} (w : Gt → ℝ) (hw : ∀ g, 0 ≤ w g) (m₀ m₁ δ : ℝ)
    (hm₀ : 0 < m₀) (hlo : 1 - δ ≤ m₁ / m₀) (hhi : m₁ / m₀ ≤ 1 + δ) (g : Gt) :
    (1 - δ) * (m₀ * w g) ≤ m₁ * w g ∧ m₁ * w g ≤ (1 + δ) * (m₀ * w g) :=
  corollary_1D_drift_proof w hw m₀ m₁ δ hm₀ hlo hhi g

/-- Section 2.1 (scope of the back-exchange models): two peptides covering the same two amides,
with distinct effective rates `κ₁ ≠ κ₂` and retention profiles `(0.6, 0.9)` and `(0.9, 0.6)`,
give uptake curves that are neither proportional (as the peptide-scalar model requires) nor equal
(as the residue-consistent model requires). -/
theorem sec2_1_coupled_backexchange (κ₁ κ₂ : ℝ) (h₁ : 0 < κ₁) (h₂ : 0 < κ₂) (hne : κ₁ ≠ κ₂) :
    (¬ ∃ c : ℝ, ∀ t : ℝ, 0 < t →
        0.6 * (1 - Real.exp (-(κ₁ * t))) + 0.9 * (1 - Real.exp (-(κ₂ * t))) =
          c * (0.9 * (1 - Real.exp (-(κ₁ * t))) + 0.6 * (1 - Real.exp (-(κ₂ * t))))) ∧
      ¬ ∀ t : ℝ, 0 < t →
        0.6 * (1 - Real.exp (-(κ₁ * t))) + 0.9 * (1 - Real.exp (-(κ₂ * t))) =
          0.9 * (1 - Real.exp (-(κ₁ * t))) + 0.6 * (1 - Real.exp (-(κ₂ * t))) :=
  sec2_1_coupled_backexchange_proof κ₁ κ₂ h₁ h₂ hne

/-! ## Theorem 2 -/

section Theorem2

variable {R Pep Row₀ Row₁ Gt : Type*} [Fintype Gt]

/-- Theorem 2: if the continuous-measure outer polytope `𝓚^outer_local(S; z)` is empty, then no
apo/holo protection measures on `[P₁, ∞]` agreeing off the contact shell, with recoveries in the box
under the coupling, fit both datasets within `z` standardized units (incompatibility with the
specified local-shielding null). -/
theorem theorem_2_outer_sound [Fintype R] (D₀ : Dataset R Pep Row₀) (D₁ : Dataset R Pep Row₁)
    (S : Set R) (P₁ r : ℝ) (G : ℕ) (hP₁ : 0 < P₁) (hr : 1 < r) (hG : 2 ≤ G)
    (hk₀ : ∀ i, 0 < D₀.kint i) (hk₁ : ∀ i, 0 < D₁.kint i) (ht₀ : ∀ ρ, 0 < D₀.time ρ)
    (ht₁ : ∀ ρ, 0 < D₁.time ρ) (βmin βmax : ℝ) (δLC : Option ℝ) (z : ℝ) :
    localNullGrid D₀ D₁ S (logGrid P₁ r G) βmin βmax δLC z (D₀.outerSlack P₁ r G)
        (D₁.outerSlack P₁ r G) = ∅ →
      ¬ localNullContinuous D₀ D₁ S P₁ βmin βmax δLC z :=
  theorem_2_outer_sound_proof D₀ D₁ S P₁ r G hP₁ hr hG hk₀ hk₁ ht₀ ht₁ βmin βmax δLC z

/-- Theorem 2: every coupling constraint is linear — matched-LC is the two linear inequalities
`β¹_p - β⁰_p ≤ δ_LC β⁰_p`, `β⁰_p - β¹_p ≤ δ_LC β⁰_p` — and `𝓚_local(S; z)` (any slacks) is a compact
convex polytope. -/
theorem theorem_2_polytope [Fintype R] [Fintype Pep] (D₀ : Dataset R Pep Row₀)
    (D₁ : Dataset R Pep Row₁) (S : Set R) (node : Gt → ℝ≥0∞) (βmin βmax : ℝ) (δLC : Option ℝ)
    (z : ℝ) (δ₀ : Row₀ → ℝ) (δ₁ : Row₁ → ℝ) :
    (∀ (δ : ℝ) (β₀ β₁ : Pep → ℝ), Coupling (some δ) β₀ β₁ ↔
        ∀ p, β₁ p - β₀ p ≤ δ * β₀ p ∧ β₀ p - β₁ p ≤ δ * β₀ p) ∧
      Convex ℝ (localNullGrid D₀ D₁ S node βmin βmax δLC z δ₀ δ₁) ∧
      IsCompact (localNullGrid D₀ D₁ S node βmin βmax δLC z δ₀ δ₁) :=
  theorem_2_polytope_proof D₀ D₁ S node βmin βmax δLC z δ₀ δ₁

/-- Theorem 2, single-state guardrail: a feasible joint null projects onto feasible single-state
polytopes, so `z_local ≥ max(z_base⁰, z_base¹)` (infima over `z ≥ 0` of non-emptiness). -/
theorem theorem_2_baseline (D₀ : Dataset R Pep Row₀) (D₁ : Dataset R Pep Row₁) (S : Set R)
    (node : Gt → ℝ≥0∞) (βmin βmax : ℝ) (δLC : Option ℝ) (δ₀ : Row₀ → ℝ) (δ₁ : Row₁ → ℝ)
    (hfeas : ∃ z, 0 ≤ z ∧ (localNullGrid D₀ D₁ S node βmin βmax δLC z δ₀ δ₁).Nonempty) :
    sInf {z | 0 ≤ z ∧ (D₀.feasSet node (fun _ => βmin) (fun _ => βmax) z δ₀).Nonempty} ≤
        sInf {z | 0 ≤ z ∧ (localNullGrid D₀ D₁ S node βmin βmax δLC z δ₀ δ₁).Nonempty} ∧
      sInf {z | 0 ≤ z ∧ (D₁.feasSet node (fun _ => βmin) (fun _ => βmax) z δ₁).Nonempty} ≤
        sInf {z | 0 ≤ z ∧ (localNullGrid D₀ D₁ S node βmin βmax δLC z δ₀ δ₁).Nonempty} :=
  theorem_2_baseline_proof D₀ D₁ S node βmin βmax δLC δ₀ δ₁ hfeas

/-- Section 2.2 (scope): unchanged protection with a twofold shift in the intrinsic rate gives
curves `1 - e^{-t}` and `1 - e^{-2t}` whose ratio `1 + e^{-t}` is not constant, so no constant
recovery ratio reconciles them. -/
theorem sec2_2_rate_shift :
    (∀ t : ℝ, 0 < t → (1 - Real.exp (-(2 * t))) / (1 - Real.exp (-t)) = 1 + Real.exp (-t)) ∧
      ¬ ∃ c : ℝ, ∀ t : ℝ, 0 < t → 1 - Real.exp (-(2 * t)) = c * (1 - Real.exp (-t)) :=
  sec2_2_rate_shift_proof

end Theorem2

/-! ## Theorem 3 -/

/-- Theorem 3, Eq. (8), the algebra: for `q_i` on `N ≥ 1` amides with `μ_D = ∑ q_i`,
`∑ q_i (1 - q_i) = μ_D (1 - μ_D/N) - ∑ (q_i - μ_D/N)² ≤ μ_D (1 - μ_D/N)`, with equality iff all
`q_i = μ_D / N`. -/
theorem theorem_3_identity {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (q : ι → ℝ) :
    ∑ i ∈ s, q i * (1 - q i) =
        (∑ i ∈ s, q i) * (1 - (∑ i ∈ s, q i) / s.card) -
          ∑ i ∈ s, (q i - (∑ j ∈ s, q j) / s.card) ^ 2 ∧
      ∑ i ∈ s, q i * (1 - q i) ≤ (∑ i ∈ s, q i) * (1 - (∑ i ∈ s, q i) / s.card) ∧
      (∑ i ∈ s, q i * (1 - q i) = (∑ i ∈ s, q i) * (1 - (∑ i ∈ s, q i) / s.card) ↔
        ∀ i ∈ s, q i = (∑ j ∈ s, q j) / s.card) :=
  theorem_3_identity_proof s hs q

/-- Theorem 3, Eq. (8): mutually independent retained-deuterium indicators `Y_i ∼ Bern(q_i)` (with
arbitrary heterogeneous `q_i`) have `Var(∑ Y_i) = ∑ q_i (1 - q_i) ≤ μ_D (1 - μ_D / N)`. -/
theorem theorem_3_variance {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (s : Finset ι) (hs : s.Nonempty) (Y : ι → Ω → ℝ) (q : ι → ℝ)
    (hYm : ∀ i, Measurable (Y i)) (hY01 : ∀ i, ∀ᵐ ω ∂P, Y i ω = 0 ∨ Y i ω = 1)
    (hq : ∀ i, ∫ ω, Y i ω ∂P = q i) (hind : iIndepFun Y P) :
    variance (fun ω => ∑ i ∈ s, Y i ω) P = ∑ i ∈ s, q i * (1 - q i) ∧
      variance (fun ω => ∑ i ∈ s, Y i ω) P ≤ (∑ i ∈ s, q i) * (1 - (∑ i ∈ s, q i) / s.card) :=
  theorem_3_variance_proof P s hs Y q hYm hY01 hq hind

/-- Theorem 3, Eq. (9): for `M_obs(t) = B(t) + Δm X_p(t)` with `X_p = ∑ Y_i` as above, undeuterated
envelope `M_obs(0) = B(0)`, `Var B(t) = Var B(0)`, `Cov(B(t), X_p) = 0` and `E B(t) = E B(0)`:
`D̄_p = (E M_obs(t) - E M_obs(0)) / Δm = μ_D` and
`ΔVar_p = (Var M_obs(t) - Var M_obs(0)) / Δm² ≤ D̄_p (1 - D̄_p / N_p)`. -/
theorem theorem_3_envelope {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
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
          (1 - ((∫ ω, (Bt ω + Δm * ∑ i ∈ s, Y i ω) ∂P - ∫ ω, B₀ ω ∂P) / Δm) / s.card) :=
  theorem_3_envelope_proof P s hs Y q hYm hY01 hq hind B₀ Bt Δm hΔm hB₀ hBt hvar hcov hmean

/-! ## Theorem 4 -/

/-- Theorem 4A: `⟨ΔG_i^score⟩` is linear in `w`, and on a nonempty `𝓕_∞(z)` its minimum and maximum
are attained and bound every feasible value (exact worst-case bounds on the finite grid). -/
theorem theorem_4A {R Pep Row Gt : Type*} [Fintype R] [Fintype Pep] [Fintype Gt]
    (D : Dataset R Pep Row) (Pg : Gt → ℝ) (RT : ℝ) (βmin βmax : Pep → ℝ) (z : ℝ) (i : R)
    (hne : (D.feasSet (fun g => ENNReal.ofReal (Pg g)) βmin βmax z 0).Nonempty) :
    IsLinearMap ℝ (fun w : R → Gt → ℝ => logProtScore Pg RT w i) ∧
      ∃ xlo ∈ D.feasSet (fun g => ENNReal.ofReal (Pg g)) βmin βmax z 0,
        ∃ xhi ∈ D.feasSet (fun g => ENNReal.ofReal (Pg g)) βmin βmax z 0,
          ∀ x ∈ D.feasSet (fun g => ENNReal.ofReal (Pg g)) βmin βmax z 0,
            logProtScore Pg RT xlo.1 i ≤ logProtScore Pg RT x.1 i ∧
              logProtScore Pg RT x.1 i ≤ logProtScore Pg RT xhi.1 i :=
  theorem_4A_proof D Pg RT βmin βmax z i hne

/-- Theorem 4B: residues `i ∼ j` with the same peptide incidence (`i ∈ 𝓘_p ⟺ j ∈ 𝓘_p` for all
`p`): swapping their effective exchange-rate distributions leaves every true peptide uptake
`∑_{a ∈ 𝓘_p} ∫ (1 - e^{-κ t}) dμ̃_a(κ)` unchanged, at every time `t` (hence also every
peptide-scalar observed uptake `β_p⁻¹ D_p^true`). -/
theorem theorem_4B_swap {R Pep : Type*} [DecidableEq R] (amides : Pep → Finset R) (i j : R)
    (hij : ∀ p, i ∈ amides p ↔ j ∈ amides p) (ν : R → Measure ℝ) (t : ℝ) (p : Pep) :
    ∑ a ∈ amides p, ∫ κ, (1 - Real.exp (-(κ * t))) ∂(ν (Equiv.swap i j a)) =
      ∑ a ∈ amides p, ∫ κ, (1 - Real.exp (-(κ * t))) ∂(ν a) :=
  theorem_4B_swap_proof amides i j hij ν t p

/-- Theorem 4B: when `k_lo = max(k_i, k_j)/P_max ≤ min(k_i, k_j)/P_min`, every rate `κ` in
`[k_lo, min(k_i, k_j)/P_min]` is an admissible effective rate for both residues: `k_i/κ` and
`k_j/κ` lie in `[P_min, P_max]`. -/
theorem theorem_4B_support (ki kj Pmin Pmax : ℝ) (hki : 0 < ki) (hkj : 0 < kj)
    (hPmin : 0 < Pmin) (hPmax : 0 < Pmax) (hcond : max ki kj / Pmax ≤ min ki kj / Pmin) (κ : ℝ)
    (hκ : κ ∈ Set.Icc (max ki kj / Pmax) (min ki kj / Pmin)) :
    ki / κ ∈ Set.Icc Pmin Pmax ∧ kj / κ ∈ Set.Icc Pmin Pmax :=
  theorem_4B_support_proof ki kj Pmin Pmax hki hkj hPmin hPmax hcond κ hκ

/-- Theorem 4C, Eq. (10): for one peptide with intervals `[D^lo_m, D^hi_m]` (`D^lo ≤ D^hi`),
`z ≥ 0`, `σ > 0`, `β_min > 0`: a continuous `β ∈ [β_min, β_max]` with, at each timepoint separately,
some `D^pred_m ∈ [D^lo_m, D^hi_m]` and `|D^obs_m - β⁻¹ D^pred_m| ≤ z σ_m`, exists iff some
`β ∈ [β_min, β_max]` solves the undivided linear system
`β (D^obs_m + z σ_m) ≥ D^lo_m`, `β (D^obs_m - z σ_m) ≤ D^hi_m` for all `m`. -/
theorem theorem_4C_equiv {M : Type*} (obs sig Dlo Dhi : M → ℝ) (z βmin βmax : ℝ) (hz : 0 ≤ z)
    (hsig : ∀ m, 0 < sig m) (hle : ∀ m, Dlo m ≤ Dhi m) (hβmin : 0 < βmin) :
    (∃ β ∈ Set.Icc βmin βmax, ∀ m, ∃ Dpred ∈ Set.Icc (Dlo m) (Dhi m),
        |obs m - β⁻¹ * Dpred| ≤ z * sig m) ↔
      ∃ β ∈ Set.Icc βmin βmax, ∀ m,
        Dlo m ≤ β * (obs m + z * sig m) ∧ β * (obs m - z * sig m) ≤ Dhi m :=
  theorem_4C_equiv_proof obs sig Dlo Dhi z βmin βmax hz hsig hle hβmin

/-- Theorem 4C: the timewise band is an outer relaxation of a single static profile: any
`P_i ∈ [P^lo_i, P^hi_i]` gives `D^lo ≤ ∑_{i ∈ 𝓘_p} (1 - e^{-k_i t / P_i}) ≤ D^hi`. -/
theorem theorem_4C_timewise {R : Type*} (I : Finset R) (k : R → ℝ) (t : ℝ) (Plo Phi P : R → ℝ)
    (hk : ∀ i, 0 ≤ k i) (ht : 0 ≤ t) (hPlo : ∀ i, 0 < Plo i) (hP : ∀ i, P i ∈ Set.Icc (Plo i) (Phi i)) :
    ∑ i ∈ I, (1 - Real.exp (-(k i * t / Phi i))) ≤ ∑ i ∈ I, (1 - Real.exp (-(k i * t / P i))) ∧
      ∑ i ∈ I, (1 - Real.exp (-(k i * t / P i))) ≤ ∑ i ∈ I, (1 - Real.exp (-(k i * t / Plo i))) :=
  theorem_4C_timewise_proof I k t Plo Phi P hk ht hPlo hP

/-! ## Theorem 5 -/

/-- Theorem 5: adding peptides, timepoints and calibration constraints (keeping every existing
peptide and timepoint) gives `proj_𝓦 𝓕^new(z) ⊆ proj_𝓦 𝓕^old(z)`; if `𝓕^new(z)` is nonempty, every
worst-case log-protection width shrinks weakly (`W_i^new ≤ W_i^old`, for `RT ≥ 0`); and a true
`(w*, β*_old)` satisfying the added calibration constraints, with added recoveries in the box that fit
the added rows, stays in `proj_𝓦 𝓕^new(z)`. -/
theorem theorem_5 {R Pep PepAdd Row RowAdd Gt : Type*} [Fintype Gt]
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
        wstar ∈ Prod.fst '' augmentedFeasSet D' (fun g => ENNReal.ofReal (Pg g)) βmin' βmax' z Cal :=
  theorem_5_proof D D' hext Pg βmin βmax βmin' βmax' hbox Cal z

/-- Section 2.4 (superset nuance (1)): with `n_skip = 2` and no proline, cleaving peptide `1–6` at
`3|4` drops exchangeable amides `4` and `5`: `𝓘(1–6) = {3,4,5,6}`, `𝓘(1–3) ∪ 𝓘(4–6) = {3,6}`. -/
theorem sec2_4_cleavage_example :
    exchangeable (fun _ => false) 1 6 = {3, 4, 5, 6} ∧
      exchangeable (fun _ => false) 1 3 ∪ exchangeable (fun _ => false) 4 6 = {3, 6} :=
  sec2_4_cleavage_example_proof

/-- Section 2.4 (superset nuance (2)): at one timepoint where two residues contribute `0.4` and
`0.6`, a peptide covering only the first residue observed at `0.4` is fit exactly both by the
original state with `β = 1.0` and by the swapped state with `β = 1.5`, while the original peptide
(covering both) sees `1.0` in both states. -/
theorem sec2_4_ambiguity_example :
    (1.0 : ℝ)⁻¹ * 0.4 = 0.4 ∧ (1.5 : ℝ)⁻¹ * 0.6 = 0.4 ∧ (0.4 : ℝ) + 0.6 = 0.6 + 0.4 :=
  sec2_4_ambiguity_example_proof

/-! ## Open Question 7.2 -/

open Classical in
/-- Open Question 7.2: `B` interval peptides `[a_b, c_b]` on a line of positions isolate at most
`2B - 1` covered positions — positions whose peptide-incidence set is shared by no other covered
position (hence isolating all but `k` of `C` covered positions needs `2B - 1 ≥ C - k`). -/
theorem oq_7_2_isolated_le (B : ℕ) (hB : 1 ≤ B) (a c : Fin B → ℤ) (hac : ∀ b, a b ≤ c b) :
    ((Finset.univ.biUnion (fun b => Finset.Icc (a b) (c b))).filter (fun x =>
        ∀ y ∈ Finset.univ.biUnion (fun b => Finset.Icc (a b) (c b)), y ≠ x →
          (Finset.univ.filter (fun b => x ∈ Finset.Icc (a b) (c b))) ≠
            Finset.univ.filter (fun b => y ∈ Finset.Icc (a b) (c b)))).card ≤ 2 * B - 1 :=
  oq_7_2_isolated_le_proof B hB a c hac

end HDXCone
