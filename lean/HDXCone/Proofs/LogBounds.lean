-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HDXCone.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Sharp bounds for the first and second derivatives in log coordinates. -/

open Real Set
noncomputable section
namespace HDXCone.LogGrid

private def peak : ℝ := (3 + √5) / 2
private def posPart (u : ℝ) : ℝ := u * (u - 1) * exp (-u)

private lemma peak_gt : 1 < peak := by
  unfold peak
  linarith [Real.sqrt_nonneg 5]

private lemma peak_root : peak ^ 2 - 3 * peak + 1 = 0 := by
  unfold peak
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]

private lemma deriv_posPart (u : ℝ) :
    HasDerivAt posPart ((-u ^ 2 + 3 * u - 1) * exp (-u)) u := by
  have hd := hasDerivAt_id' u
  convert (hd.mul (hd.sub_const 1)).mul hd.neg.exp using 1
  · rfl
  simp only [Pi.neg_apply, Pi.mul_apply]
  ring

private lemma posPart_le_peak {u : ℝ} (hu : 1 ≤ u) : posPart u ≤ posPart peak := by
  rcases le_total u peak with h | h
  · have hm : MonotoneOn posPart (Icc 1 peak) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (fun x _ => (deriv_posPart x).continuousAt.continuousWithinAt)
        (fun x _ => (deriv_posPart x).hasDerivWithinAt) ?_
      intro x hx
      have hxx : x ∈ Icc 1 peak := interior_subset hx
      apply mul_nonneg _ (exp_pos _).le
      have hp : 2 ≤ peak := by
        unfold peak
        have hs : (1:ℝ) < √5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
        linarith
      nlinarith [peak_root, mul_nonneg (sub_nonneg.mpr hxx.2)
        (show 0 ≤ peak + x - 3 by linarith [hxx.1])]
    exact hm ⟨hu, h⟩ ⟨peak_gt.le, le_rfl⟩ h
  · have hm : AntitoneOn posPart (Ici peak) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
        (fun x _ => (deriv_posPart x).continuousAt.continuousWithinAt)
        (fun x _ => (deriv_posPart x).hasDerivWithinAt) ?_
      intro x hx
      have hxx : peak ≤ x := interior_subset hx
      apply mul_nonpos_of_nonpos_of_nonneg _ (exp_pos _).le
      have hp : 3 / 2 ≤ peak := by unfold peak; linarith [Real.sqrt_nonneg 5]
      nlinarith [peak_root, mul_nonneg (sub_nonneg.mpr hxx)
        (show 0 ≤ peak + x - 3 by linarith)]
    exact hm le_rfl h h

private lemma peak_value : posPart peak = (2 + √5) * exp (-((3 + √5) / 2)) := by
  unfold posPart peak
  congr 1
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]

private lemma quarter_le_peak : 1 / 4 ≤ posPart peak := by
  refine le_trans ?_ (posPart_le_peak (u := 3) (by norm_num))
  rw [posPart, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
  have ht : exp 1 ≤ 11 / 4 := by linarith [Real.exp_one_lt_d9]
  have hb := pow_le_pow_left₀ (exp_pos 1).le ht 3
  rw [show (3:ℝ) = 1 + 1 + 1 by norm_num, exp_add, exp_add]
  linarith

public theorem curvature_upper {u : ℝ} (hu : 0 ≤ u) :
    |u * (1 - u) * exp (-u)| ≤ (2 + √5) * exp (-((3 + √5) / 2)) := by
  rw [← peak_value]
  rcases le_total u 1 with h | h
  · rw [abs_of_nonneg (mul_nonneg (mul_nonneg hu (sub_nonneg.mpr h)) (exp_pos _).le)]
    exact le_trans (mul_le_of_le_one_right (mul_nonneg hu (sub_nonneg.mpr h))
      (Real.exp_le_one_iff.mpr (by linarith)))
      (le_trans (by nlinarith [sq_nonneg (u - 1 / 2)]) quarter_le_peak)
  · rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hu (sub_nonpos.mpr h)) (exp_pos _).le)]
    convert posPart_le_peak h using 1
    unfold posPart
    ring

public theorem curvature_sharp :
    IsGreatest ((fun u : ℝ => |u * (1 - u) * exp (-u)|) '' Ioi 0)
      ((2 + √5) * exp (-((3 + √5) / 2))) := by
  refine ⟨⟨peak, lt_trans zero_lt_one peak_gt, ?_⟩, ?_⟩
  · change |peak * (1 - peak) * exp (-peak)| = _
    rw [show peak * (1 - peak) * exp (-peak) = -(posPart peak) by unfold posPart; ring,
      abs_neg, abs_of_nonneg (by linarith [quarter_le_peak] : 0 ≤ posPart peak), peak_value]
  · rintro _ ⟨u, hu, rfl⟩
    exact curvature_upper (le_of_lt hu)

public theorem curvature_lt_slope :
    (2 + √5) * exp (-((3 + √5) / 2)) < exp (-1) := by
  rw [exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _), ← exp_add]
  have hs : (11:ℝ) / 5 < √5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  rw [show -1 + (3 + √5) / 2 = 1 + ((√5 - 1) / 2) by ring, exp_add]
  have he : (27:ℝ) / 10 < exp 1 := by linarith [Real.exp_one_gt_d9]
  have hl := Real.add_one_le_exp ((√5 - 1) / 2)
  linarith [mul_lt_mul_of_pos_right he (exp_pos ((√5 - 1) / 2))]

public theorem slope_sharp :
    IsGreatest ((fun u : ℝ => |u * exp (-u)|) '' Ioi 0) (exp (-1)) := by
  refine ⟨⟨1, zero_lt_one, ?_⟩, ?_⟩
  · simp [abs_of_pos (Real.exp_pos _)]
  · rintro _ ⟨u, hu, rfl⟩
    have hu' : 0 < u := hu
    change |u * exp (-u)| ≤ exp (-1)
    rw [abs_of_pos (by positivity), exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _),
      ← exp_add]
    linarith [Real.add_one_le_exp (-1 + u)]

private lemma majorize {f f' f'' : ℝ → ℝ} {C : ℝ}
    (h : ∀ x, HasDerivAt f (f' x) x) (h' : ∀ x, HasDerivAt f' (f'' x) x)
    (hC : 0 ≤ C) (hbound : ∀ x, -C ≤ f'' x)
    (a b t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    f ((1 - t) * a + t * b) - ((1 - t) * f a + t * f b) ≤ C / 8 * (b - a) ^ 2 := by
  have hd (x : ℝ) : HasDerivAt (fun y => f y + C / 2 * y ^ 2) (f' x + C * x) x := by
    convert (h x).add (((hasDerivAt_id' x).pow 2).const_mul (C / 2)) using 1
    norm_num
    ring
  have hd' (x : ℝ) : HasDerivAt (fun y => f' y + C * y) (f'' x + C) x := by
    convert (h' x).add ((hasDerivAt_id' x).const_mul C) using 1
    ring
  have hc : ConvexOn ℝ univ (fun y => f y + C / 2 * y ^ 2) :=
    convexOn_of_hasDerivWithinAt2_nonneg convex_univ
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).hasDerivWithinAt)
      (fun x _ => (hd' x).hasDerivWithinAt) (fun x _ => by linarith [hbound x])
  have hi := hc.2 (mem_univ a) (mem_univ b) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at hi
  linarith only [hi, mul_nonneg hC (sq_nonneg ((2 * t - 1) * (b - a)))]

private lemma logDeriv (k s : ℝ) :
    HasDerivAt (fun x => 1 - exp (-(k * exp (-x))))
      (-(k * exp (-s)) * exp (-(k * exp (-s)))) s := by
  have hu := (hasDerivAt_id' s).neg.exp.const_mul k
  convert hu.neg.exp.const_sub 1 using 1
  simp only [Pi.neg_apply]
  ring

private lemma logDeriv₂ (k s : ℝ) :
    HasDerivAt (fun x => -(k * exp (-x)) * exp (-(k * exp (-x))))
      (k * exp (-s) * (1 - k * exp (-s)) * exp (-(k * exp (-s)))) s := by
  have hu := (hasDerivAt_id' s).neg.exp.const_mul k
  convert hu.neg.mul hu.neg.exp using 1
  simp only [Pi.neg_apply]
  ring

public theorem log_kernel_curvature (k s : ℝ) :
    deriv (deriv (fun x => 1 - exp (-(k * exp (-x))))) s =
      k * exp (-s) * (1 - k * exp (-s)) * exp (-(k * exp (-s))) := by
  rw [show deriv (fun x => 1 - exp (-(k * exp (-x)))) =
      (fun x => -(k * exp (-x)) * exp (-(k * exp (-x)))) from funext
        (fun x => (logDeriv k x).deriv)]
  exact (logDeriv₂ k s).deriv

public theorem log_cell {k : ℝ} (hk : 0 ≤ k) (a b t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    |(1 - exp (-(k * exp (-((1 - t) * a + t * b))))) -
      ((1 - t) * (1 - exp (-(k * exp (-a)))) + t * (1 - exp (-(k * exp (-b)))))| ≤
      ((2 + √5) * exp (-((3 + √5) / 2))) / 8 * (b - a) ^ 2 := by
  have hC : 0 ≤ (2 + √5) * exp (-((3 + √5) / 2)) := by positivity
  have hb (s : ℝ) := abs_le.mp (curvature_upper (mul_nonneg hk (exp_pos (-s)).le))
  refine abs_le.mpr ⟨?_, majorize (logDeriv k) (logDeriv₂ k) hC (fun s => (hb s).1) a b t ht⟩
  have hm := majorize (fun x => (logDeriv k x).neg) (fun x => (logDeriv₂ k x).neg)
    hC (fun s => neg_le_neg (hb s).2) a b t ht
  simp only [Pi.neg_apply] at hm
  linarith only [hm]

end HDXCone.LogGrid
