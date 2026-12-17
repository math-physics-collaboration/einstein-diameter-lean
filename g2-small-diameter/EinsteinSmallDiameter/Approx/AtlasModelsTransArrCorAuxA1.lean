import EinsteinSmallDiameter.Approx.AtlasModelsTransArr
import EinsteinSmallDiameter.Approx.AtlasModelsTransHiBounds

/-! Helpers for `AtlasModelsTransArrCor.lean`: B1, B2. -/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models BulkTorsion

theorem traA_aff_eq (P : Params) (s : ℝ) (ξ : E7) (g : AllowedMap) (ε : Fin 7 → Bool) (hg : g.A = signIso ε)
    (κ : ℝ) (v w x : E7) :
    traAff P s ξ g κ v w x = g.toFun x + κ • E7.e 0 +
      s • (g.A (trhB P (ξ + v) (x - v)) - trhB P (ξ + w) (ξ + g.toFun x)) := by
  ext i
  fin_cases i <;> simp [traAff, AllowedMap.toFun, hg, trhStar, trh_B_coord, GroupAux.coord_signIso, GroupAux.sgn] <;>
    split_ifs <;> ring

theorem traA_B_add (P : Params) (a b x : E7) : trhB P (a + b) x = trhB P a x + trhB P b x := by
  ext i
  simp only [E7.coord_add, trh_B_coord]
  split_ifs <;> ring

theorem traA_B_neg (P : Params) (a x : E7) : trhB P (-a) x = - trhB P a x := by
  ext i
  simp only [map_neg, trh_B_coord]
  split_ifs <;> ring

theorem traA_B_self (P : Params) (a : E7) : trhB P a a = 0 := by
  ext i
  simp only [trh_B_coord, map_zero]
  split_ifs <;> ring

/-- `trhB` reads only the base coordinates `2..5` of `a`; a bound of these gives a bound of `trhB`. -/
theorem traA_B_base (P : Params) (ξ : E7) (M : ℝ) (hξ : ∀ i : Fin 4, |E7.coord (bIdx i) ξ| ≤ M) (x : E7) :
    ‖trhB P ξ x‖ ≤ 8 * Scales.mt P * M * ‖x‖ := by
  set ξh : E7 := E7.ofFun ![0, 0, E7.coord 2 ξ, E7.coord 3 ξ, E7.coord 4 ξ, E7.coord 5 ξ, 0] with hξh
  have e : trhB P ξ x = trhB P ξh x := by
    ext i
    simp [trh_B_coord, hξh, E7.coord_ofFun]
  have h2 := hξ 0
  have h3 := hξ 1
  have h4 := hξ 2
  have h5 := hξ 3
  simp only [bIdx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h2 h3 h4 h5
  have hM : 0 ≤ M := (abs_nonneg _).trans h2
  have hn : ‖ξh‖ ≤ 2 * M := by
    have : ‖ξh‖ ^ 2 ≤ (2 * M) ^ 2 := by
      rw [E7.norm_sq_eq, Fin.sum_univ_seven]
      simp only [hξh, E7.coord_ofFun]
      simp
      have := sq_abs (E7.coord 2 ξ)
      have := sq_abs (E7.coord 3 ξ)
      have := sq_abs (E7.coord 4 ξ)
      have := sq_abs (E7.coord 5 ξ)
      nlinarith [abs_nonneg (E7.coord 2 ξ), abs_nonneg (E7.coord 3 ξ), abs_nonneg (E7.coord 4 ξ),
        abs_nonneg (E7.coord 5 ξ)]
    exact abs_le_of_sq_le_sq' this (by linarith) |>.2
  rw [e]
  have := trhX_B_norm P ξh x
  have hm : 0 ≤ Scales.mt P := abx_mt_nonneg P
  calc _ ≤ 4 * Scales.mt P * ‖ξh‖ * ‖x‖ := this
    _ ≤ 4 * Scales.mt P * (2 * M) * ‖x‖ := by gcongr
    _ = _ := by ring

theorem traA_B_anti (P : Params) (a x : E7) : trhB P a x = - trhB P x a := by
  ext i
  simp only [map_neg, trh_B_coord]
  split_ifs <;> ring

theorem traA_B_sum (P : Params) (ξ v : E7) (M : ℝ) (hξ : ∀ i : Fin 4, |E7.coord (bIdx i) ξ| ≤ M) (y : E7) :
    ‖trhB P (ξ + v) y‖ ≤ 4 * Scales.mt P * (2 * M + ‖v‖) * ‖y‖ := by
  rw [traA_B_add]
  have h1 := traA_B_base P ξ M hξ y
  have h2 := trhX_B_norm P v y
  calc _ ≤ ‖trhB P ξ y‖ + ‖trhB P v y‖ := norm_add_le _ _
    _ ≤ _ := by nlinarith

theorem traA_affL_apply (P : Params) (s : ℝ) (ξ : E7) (g : AllowedMap) (ε : Fin 7 → Bool) (hg : g.A = signIso ε)
    (v w ζ : E7) :
    traAffL P s ξ g v w ζ = g.A ζ + s • (g.A (trhB P (ξ + v) ζ) - trhB P (ξ + w) (g.A ζ)) := by
  ext i
  fin_cases i <;> simp [traAffL, hg, trh_B_coord, GroupAux.coord_signIso, GroupAux.sgn] <;>
    split_ifs <;> ring

theorem traA_aff_dev (P : Params) (s : ℝ) (hs : 0 ≤ s) (ξ : E7) (g : AllowedMap) (ε : Fin 7 → Bool)
    (hg : g.A = signIso ε) (κ : ℝ) (v w : E7) (Mξ : ℝ) (hξ : ∀ i : Fin 4, |E7.coord (bIdx i) ξ| ≤ Mξ) :
    (∀ x, ‖traAff P s ξ g κ v w x - (g.toFun x + κ • E7.e 0)‖ ≤
      16 * Scales.mt P * s * ((Mξ + ‖v‖) * ‖x - v‖ + Mξ * ‖g.toFun x‖ + ‖w‖ * Mξ + ‖w‖ * ‖g.toFun x‖)) ∧
    ‖traAffL P s ξ g v w - g.A.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤
      16 * Scales.mt P * s * (2 * Mξ + ‖v‖ + ‖w‖) := by
  have hm : 0 ≤ Scales.mt P := abx_mt_nonneg P
  have hM : 0 ≤ Mξ := (abs_nonneg _).trans (hξ 0)
  constructor
  · intro x
    rw [traA_aff_eq P s ξ g ε hg κ v w x, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
    set y := x - v
    set u := g.toFun x
    have e : trhB P (ξ + w) (ξ + u) = trhB P ξ u - trhB P ξ w + trhB P w u := by
      rw [traA_B_add, map_add, map_add, traA_B_self, traA_B_anti P w ξ]
      abel
    have h1 := traA_B_sum P ξ v Mξ hξ y
    have h2 := traA_B_base P ξ Mξ hξ u
    have h3 := traA_B_base P ξ Mξ hξ w
    have h4 := trhX_B_norm P w u
    have hA : ‖g.A (trhB P (ξ + v) y)‖ = ‖trhB P (ξ + v) y‖ := g.A.norm_map _
    have h5 : ‖g.A (trhB P (ξ + v) y) - trhB P (ξ + w) (ξ + u)‖ ≤
        ‖trhB P (ξ + v) y‖ + (‖trhB P ξ u‖ + ‖trhB P ξ w‖ + ‖trhB P w u‖) := by
      rw [e]
      have := norm_sub_le (g.A (trhB P (ξ + v) y)) (trhB P ξ u - trhB P ξ w + trhB P w u)
      have := norm_add_le (trhB P ξ u - trhB P ξ w) (trhB P w u)
      have := norm_sub_le (trhB P ξ u) (trhB P ξ w)
      linarith
    have hy := norm_nonneg y
    have hu := norm_nonneg u
    have hw := norm_nonneg w
    have hv := norm_nonneg v
    have : ‖g.A (trhB P (ξ + v) y) - trhB P (ξ + w) (ξ + u)‖ ≤
        16 * Scales.mt P * ((Mξ + ‖v‖) * ‖y‖ + Mξ * ‖u‖ + ‖w‖ * Mξ + ‖w‖ * ‖u‖) := by
      have a1 : 0 ≤ Scales.mt P * Mξ * ‖y‖ := by positivity
      have a2 : 0 ≤ Scales.mt P * ‖v‖ * ‖y‖ := by positivity
      have a3 : 0 ≤ Scales.mt P * Mξ * ‖u‖ := by positivity
      have a4 : 0 ≤ Scales.mt P * ‖w‖ * Mξ := by positivity
      have a5 : 0 ≤ Scales.mt P * ‖w‖ * ‖u‖ := by positivity
      nlinarith
    calc s * _ ≤ s * (16 * Scales.mt P * ((Mξ + ‖v‖) * ‖y‖ + Mξ * ‖u‖ + ‖w‖ * Mξ + ‖w‖ * ‖u‖)) :=
          mul_le_mul_of_nonneg_left this hs
      _ = _ := by ring
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun ζ => ?_)
    have e : (traAffL P s ξ g v w - g.A.toContinuousLinearEquiv.toContinuousLinearMap) ζ =
        s • (g.A (trhB P (ξ + v) ζ) - trhB P (ξ + w) (g.A ζ)) := by
      rw [ContinuousLinearMap.sub_apply, traA_affL_apply P s ξ g ε hg]
      simp
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
    have h1 := traA_B_sum P ξ v Mξ hξ ζ
    have h2 := traA_B_sum P ξ w Mξ hξ (g.A ζ)
    have hA : ‖g.A ζ‖ = ‖ζ‖ := g.A.norm_map _
    have hA2 : ‖g.A (trhB P (ξ + v) ζ)‖ = ‖trhB P (ξ + v) ζ‖ := g.A.norm_map _
    have h5 : ‖g.A (trhB P (ξ + v) ζ) - trhB P (ξ + w) (g.A ζ)‖ ≤
        ‖trhB P (ξ + v) ζ‖ + ‖trhB P (ξ + w) (g.A ζ)‖ := by
      have := norm_sub_le (g.A (trhB P (ξ + v) ζ)) (trhB P (ξ + w) (g.A ζ))
      linarith
    rw [hA] at h2
    have hz := norm_nonneg ζ
    have hv := norm_nonneg v
    have hw := norm_nonneg w
    have a1 : 0 ≤ Scales.mt P * Mξ * ‖ζ‖ := by positivity
    have a2 : 0 ≤ Scales.mt P * ‖v‖ * ‖ζ‖ := by positivity
    have a3 : 0 ≤ Scales.mt P * ‖w‖ * ‖ζ‖ := by positivity
    have : ‖g.A (trhB P (ξ + v) ζ) - trhB P (ξ + w) (g.A ζ)‖ ≤
        16 * Scales.mt P * (2 * Mξ + ‖v‖ + ‖w‖) * ‖ζ‖ := by nlinarith
    calc s * _ ≤ s * (16 * Scales.mt P * (2 * Mξ + ‖v‖ + ‖w‖) * ‖ζ‖) :=
          mul_le_mul_of_nonneg_left this hs
      _ = _ := by ring

end Approx
end EinsteinSmallDiameter
