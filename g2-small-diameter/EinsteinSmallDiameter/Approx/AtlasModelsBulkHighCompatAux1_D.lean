import EinsteinSmallDiameter.Approx.DiamBulkAux4
import EinsteinSmallDiameter.Approx.AtlasBulkThetaAux3
import EinsteinSmallDiameter.Approx.BulkTorsionAux

/-!
# Helper for `bsa_angle`: `θ` along `y ↦ rot (a y) (c y)`

`θ(d(rot_a c)ξ) = g_s da(ξ) + θ(dc ξ)`: `θ̃(generator) = g_s`, `rot_t^*θ̃ = θ̃`.
-/

open scoped ContDiff Manifold
open Set Filter Topology Bundle Manifold

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil BulkTorsion

local notation "𝓘₇" => 𝓘(ℝ, E7)

section
variable {P : Params} {F' : TauCeti.SmoothForm 𝓘(ℝ, E6) HcircOpens ℝ 2} (D : BulkDatum P F')
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem bsa_rot_theta (a : E → ℝ) (c : E → D.P) (x : E) (ha : DifferentiableAt ℝ a x)
    (hc : MDifferentiableAt 𝓘(ℝ, E) 𝓘₇ c x) (ξ : E) :
    D.θ.val (D.rot (a x) (c x)) ![mfderiv 𝓘(ℝ, E) 𝓘₇ (fun y => D.rot (a y) (c y)) x ξ] =
      P.gs * fderiv ℝ a x ξ + D.θ.val (c x) ![mfderiv 𝓘(ℝ, E) 𝓘₇ c x ξ] := by
  have hJs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘₇) 𝓘₇ ∞ (fun z : ℝ × D.P => D.rot z.1 z.2) := D.rot_smooth_joint
  have had : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) a x := ha.mdifferentiableAt
  have hpair : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod 𝓘₇) (fun y : E => (a y, c y)) x := had.prodMk hc
  have hmpair : mfderiv 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod 𝓘₇) (fun y : E => (a y, c y)) x ξ =
      (fderiv ℝ a x ξ, mfderiv 𝓘(ℝ, E) 𝓘₇ c x ξ) := by
    have h1 := mfderiv_prodMk (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘₇)
      (f := a) (g := c) (x := x) had hc
    have h3 := congrArg (fun L => L ξ) h1
    refine h3.trans ?_
    refine Prod.ext ?_ rfl
    show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) a x ξ = fderiv ℝ a x ξ
    rw [mfderiv_eq_fderiv]; rfl
  have hJd : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘₇) 𝓘₇ (fun z : ℝ × D.P => D.rot z.1 z.2) (a x, c x) :=
    hJs.mdifferentiableAt (by simp)
  have h1 := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℝ).prod 𝓘₇) (I'' := 𝓘₇) x hJd hpair
  have h2 := congrArg (fun L => L ξ) h1
  simp only [ContinuousLinearMap.comp_apply] at h2
  have hv : mfderiv 𝓘(ℝ, E) 𝓘₇ (fun y => D.rot (a y) (c y)) x ξ =
      fderiv ℝ a x ξ • mfderiv 𝓘(ℝ, ℝ) 𝓘₇ (fun r => D.rot r (c x)) (a x) 1 +
        mfderiv 𝓘₇ 𝓘₇ (D.rot (a x)) (c x) (mfderiv 𝓘(ℝ, E) 𝓘₇ c x ξ) := by
    refine (show mfderiv 𝓘(ℝ, E) 𝓘₇ (fun y => D.rot (a y) (c y)) x ξ = mfderiv 𝓘(ℝ, E) 𝓘₇
      ((fun z : ℝ × D.P => D.rot z.1 z.2) ∘ fun y : E => (a y, c y)) x ξ from rfl).trans (h2.trans ?_)
    show (mfderiv (𝓘(ℝ, ℝ).prod 𝓘₇) 𝓘₇ (fun z : ℝ × D.P => D.rot z.1 z.2) (a x, c x))
      (mfderiv 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod 𝓘₇) (fun y : E => (a y, c y)) x ξ) = _
    rw [hmpair]
    have hsplit : ∀ (r : ℝ) (u : E7), ((r, u) : ℝ × E7) =
        r • ((1 : ℝ), (0 : E7)) + ((0 : ℝ), u) := by
      intro r u; ext <;> simp
    erw [hsplit]
    erw [map_add, map_smul]
    erw [dbm_rotJ_fst D (c x) (a x), dbm_rotJ_snd D (c x) (a x)]
  rw [hv]
  show D.θ.val (D.rot (a x) (c x)) ![_ + _] = _
  erw [dbm_alt1_add, bt_alt1_smul, dbm_rotVel D (c x) (a x), dbm_theta_rot D (c x) (a x) _]
  ring

end

end Approx
end EinsteinSmallDiameter
