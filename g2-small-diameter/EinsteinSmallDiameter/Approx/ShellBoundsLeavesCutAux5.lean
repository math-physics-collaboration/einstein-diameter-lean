import EinsteinSmallDiameter.Approx.ShellBoundsLeavesCutAux4
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesCutAux3

/-!
# The reference 1-form `ω_ρ = T(g_s r_Y/ρ) d(g_s r_Y)` and its reading in the end chart

`sbcOmh P AH ρ` is a rough 1-form on `ℝ³ × Y`, equal to `d(g_s r_Y)` where `g_s r_Y ≥ ρ/4` and to `0` where
`g_s r_Y ≤ ρ/16` (where `r_Y` is not smooth). `sblcx_end_reading`: in the unwrapped end chart at a centre of `{g_s|x₀| ≤ 2ρ}`
the scaled reading `s⁻¹ Ψ^*ω_ρ` has jets of order `≤ 3` bounded by a universal constant.
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
namespace SblcAux

open Construction Existence Nil AHEndModel Models
open ShellReduceAux Phi1RR2

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- `g_s r_Y` on `ℝ³ × Y`. -/
noncomputable def sbcFS (P : Params) (AH : AtiyahHitchinData) (x : E3 × AH.Y) : ℝ := P.gs * AH.r x.2

/-- The 1-form `T(g_s r_Y/ρ) · d(g_s r_Y)` on `ℝ³ × Y`. -/
noncomputable def sbcOmh (P : Params) (AH : AtiyahHitchinData) (ρ : ℝ) :
    TauCeti.RoughForm 𝓘₇ (E3 × AH.Y) ℝ 1 :=
  fun x ↦ (T (sbcFS P AH x / ρ) •
    ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1)
      (show E7 →L[ℝ] ℝ from mfderiv 𝓘₇ 𝓘(ℝ, ℝ) (sbcFS P AH) x) : Alt 1)

theorem sbcx_reading (P : Params) (AH : AtiyahHitchinData) (ρ : ℝ) (Ψ : E7 → E3 × AH.Y) (y : E7)
    (hΨ : MDifferentiableAt 𝓘₇ 𝓘₇ Ψ y) (hf : MDifferentiableAt 𝓘₇ 𝓘(ℝ, ℝ) (sbcFS P AH) (Ψ y)) :
    chartReading Ψ (sbcOmh P AH ρ) y =
      T (sbcFS P AH (Ψ y) / ρ) • ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1)
        (fderiv ℝ (fun v ↦ sbcFS P AH (Ψ v)) y) := by
  unfold chartReading sbcOmh
  have hc : mfderiv 𝓘₇ 𝓘(ℝ, ℝ) (fun v ↦ sbcFS P AH (Ψ v)) y =
      (mfderiv 𝓘₇ 𝓘(ℝ, ℝ) (sbcFS P AH) (Ψ y)).comp (mfderiv 𝓘₇ 𝓘₇ Ψ y) :=
    mfderiv_comp (I := 𝓘₇) (I' := 𝓘₇) (I'' := 𝓘(ℝ, ℝ)) y hf hΨ
  have hd : mfderiv 𝓘₇ 𝓘(ℝ, ℝ) (fun v ↦ sbcFS P AH (Ψ v)) y = fderiv ℝ (fun v ↦ sbcFS P AH (Ψ v)) y :=
    mfderiv_eq_fderiv
  have hc' : fderiv ℝ (fun v ↦ sbcFS P AH (Ψ v)) y =
      (show E7 →L[ℝ] ℝ from mfderiv 𝓘₇ 𝓘(ℝ, ℝ) (sbcFS P AH) (Ψ y)).comp (mfderiv 𝓘₇ 𝓘₇ Ψ y) := by
    rw [← hd]; exact hc
  ext m
  have hcm : ∀ (c : ℝ) (a : Alt 1), ((c • a).compContinuousLinearMap (mfderiv 𝓘₇ 𝓘₇ Ψ y)) m =
      c • (a (fun i ↦ mfderiv 𝓘₇ 𝓘₇ Ψ y (m i))) := fun c a ↦ rfl
  refine (hcm _ _).trans ?_
  rw [ContinuousAlternatingMap.smul_apply]
  congr 1
  show (mfderiv 𝓘₇ 𝓘(ℝ, ℝ) (sbcFS P AH) (Ψ y) : E7 →L[ℝ] ℝ) (mfderiv 𝓘₇ 𝓘₇ Ψ y (m 0)) =
    fderiv ℝ (fun v ↦ sbcFS P AH (Ψ v)) y (m 0)
  rw [hc']; rfl

end SblcAux
end Approx
end EinsteinSmallDiameter
