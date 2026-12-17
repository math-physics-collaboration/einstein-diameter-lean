import EinsteinSmallDiameter.Existence.SolvInstSymbOps

open scoped Manifold ContDiff
open Bundle TauCeti

set_option warn.classDefReducibility false

namespace EinsteinSmallDiameter
namespace Existence
namespace SolvOpsAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

variable (D : G2Datum)

/-- Alt-level identity. -/
theorem dirac_alt_pt (w : Alt 3) (a : Alt 4) (b : Alt 4) :
    basisForm (fun Z => topRatio w (ContinuousAlternatingMap.wedge (a.curryLeft Z) b)) =
      sdoRatB44 w a b := by
  rw [sdoRatB44_apply]
  refine congrArg basisForm (funext fun Z => ?_)
  have e : sdoCLL 3 a Z = a.curryLeft Z := sdoCLL_apply 3 a Z
  unfold sdoF44
  rw [e]
  exact congrArg (topRatio w) (ContinuousAlternatingMap.ext fun v =>
    sdoW44_raw_apply (a.curryLeft Z) b v)

set_option maxHeartbeats 800000 in
/-- `diracForm` pointwise: `𝔻(V,u) = R_Θ (μ(V,u))` with `R_Θ = sdoRatB44 φ Θ(φ)`. -/
theorem diracForm_pt (V : (x : D.M) → TangentSpace 𝓘₇ x) (u : D.M → ℝ) (x : D.M) :
    diracForm D.φ V u x =
      sdoRatB44 (D.φ x) (Theta (D.φ x)) (atPoint (k := 4) (muGen D.φ V u) x) :=
  dirac_alt_pt (D.φ x) (Theta (D.φ x)) (atPoint (k := 4) (muGen D.φ V u) x)

/-- `f ↦ basisForm (Z ↦ topRatio_φ(ι_Z Θ(φ) ∧ f))`, `Λ⁴ → Λ¹`: the bundle map of `𝔻 = R_Θ ∘ μ`. -/
noncomputable def sdoR1 (x : D.M) :
    FormBundle D.toSevenManifold 4 x →L[ℝ] FormBundle D.toSevenManifold 1 x :=
  sdoRatB44 (D.φ x) (Theta (D.φ x))

/-- The bundle map `E_s = (1-s) R_Θ + s τ₀⁻¹ B₄₄(dφ) : Λ⁴ → Λ¹` with `𝔻⁽ˢ⁾(V,u) = E_s (μ(V,u))`. -/
noncomputable def diracL (s : ℝ) (x : D.M) :
    FormBundle D.toSevenManifold 4 x →L[ℝ] FormBundle D.toSevenManifold 1 x :=
  (1 - s) • sdoR1 D x + s • sdoB1 D x

set_option maxHeartbeats 800000 in
/-- `diracL` is a smooth bundle map. -/
theorem smoothHom_diracL (s : ℝ) :
    SmoothHom 7 (FormFibre 4) (FormFibre 1) (diracL D s) := by
  refine smoothHom_form (diracL D s) fun w hw => ?_
  have h1 : TauCeti.IsSmoothForm 𝓘₇ ∞
      (show TauCeti.RoughForm 𝓘₇ D.M ℝ 1 from fun x => sdoR1 D x (w x)) :=
    sdo_isSmoothForm_basisForm sdoF44 sdoF44_add_Z sdoF44_smul_Z
      (fun w hw a b B Z => sdoF44_nat hw a b B Z) sdoF44_smooth D.φ D.ψ w
      D.smooth (sdo_ψ_smooth D) hw D.positive
  exact (h1.smul (1 - s)).add ((sdoB1_smooth D w hw).smul s)

set_option maxHeartbeats 800000 in
/-- `𝔻⁽ˢ⁾(V,u) = E_s (μ(V,u))` pointwise (uses the upstream `sdo_noether_eq`). -/
theorem diracS_pt (s : ℝ) (V : (x : D.M) → TangentSpace 𝓘₇ x) (u : D.M → ℝ) (x : D.M) :
    diracS D s V u x = diracL D s x (muGen D.φ V u x) := by
  have h1 : diracForm D.φ V u x = sdoR1 D x (muGen D.φ V u x) := diracForm_pt D V u x
  have h2 : noetherForm D.φ D.τ₀ (muGen D.φ V u) (0 : TauCeti.RoughForm 𝓘₇ D.M ℝ 5) x =
      sdoB1 D x (muGen D.φ V u x) := by
    rw [sdo_noether_eq D (muGen D.φ V u) 0 x]
    have : sdoB2 D x ((0 : TauCeti.RoughForm 𝓘₇ D.M ℝ 5) x) = 0 := map_zero _
    rw [this, add_zero]
  show (1 - s) • diracForm D.φ V u x +
      s • noetherForm D.φ D.τ₀ (muGen D.φ V u) (0 : TauCeti.RoughForm 𝓘₇ D.M ℝ 5) x =
    (1 - s) • sdoR1 D x (muGen D.φ V u x) + s • sdoB1 D x (muGen D.φ V u x)
  rw [h1, h2]
  rfl

/-- `μ(V,u) = d(ι_V ψ) + d(u φ)` in terms of the bundle maps `intL`, `scalL`. -/
theorem muGen_eq_sum (V : (x : D.M) → TangentSpace 𝓘₇ x) (u : D.M → ℝ)
    (hV : SmoothVF D.toSevenManifold V) (hu : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u) :
    muGen D.φ V u = fun x => TauCeti.mextDeriv (fun y => intL D D.ψ y (V y)) x +
      TauCeti.mextDeriv (fun y => scalL D y (TauCeti.RoughForm.ofFunction 𝓘₇ u y)) x := by
  have hu0 : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.RoughForm.ofFunction 𝓘₇ u) :=
    TauCeti.isSmoothForm_ofFunction_iff.2 hu
  have ha := (sdo_ψ_smooth D).interior hV
  have hb := isSmoothForm_scalL D _ hu0
  haveI hinf : IsManifold 𝓘₇ ∞ D.M := D.toSevenManifold.isManifold
  haveI : IsManifold 𝓘₇ 1 D.M := IsManifold.of_le (I := 𝓘₇) (M := D.M) (n := ∞) (m := 1) (by simp)
  have h1 := ha.of_le (m := 1) (by simp)
  have h2 := hb.of_le (m := 1) (by simp)
  have e := TauCeti.IsSmoothForm.mextDeriv_add h1 h2
  exact funext fun x => congrFun e x

/-- `𝔻⁽ˢ⁾(V,u) = D₁ V + D₂ u` on smooth pairs, with `D₁ = E_s ∘ d ∘ ι ψ`, `D₂ = E_s ∘ d ∘ (· φ)`. -/
theorem diracS_eq_add (s : ℝ) (V : (x : D.M) → TangentSpace 𝓘₇ x) (u : D.M → ℝ)
    (hV : SmoothVF D.toSevenManifold V) (hu : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u) :
    diracS D s V u = fun x =>
      diracL D s x (TauCeti.mextDeriv (fun y => intL D D.ψ y (V y)) x) +
      diracL D s x (TauCeti.mextDeriv (fun y => scalL D y (TauCeti.RoughForm.ofFunction 𝓘₇ u y)) x) := by
  funext x
  rw [diracS_pt D s V u x, muGen_eq_sum D V u hV hu]
  exact map_add _ _ _

variable (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7))

set_option maxHeartbeats 800000 in
/-- The vector-field part of `𝔻⁽ˢ⁾`: `V ↦ E_s (d (ι_V ψ))`. -/
noncomputable def explT_diracVec (s : ℝ) :
    ExplT 7 (CoordinateSpace 7) (FormFibre 1)
      (V₁ := fun x : D.M => TangentSpace 𝓘(ℝ, CoordinateSpace 7) x)
      (V₂ := FormBundle D.toSevenManifold 1)
      (fun V x => diracL D s x (TauCeti.mextDeriv (fun y => intL D D.ψ y (V y)) x)) :=
  (explT_muVec D o).ptComp (smoothHom_diracL D s)

set_option maxHeartbeats 800000 in
/-- The function part of `𝔻⁽ˢ⁾`: `u ↦ E_s (d (u φ))`. -/
noncomputable def explT_diracFun (s : ℝ) :
    ExplT 7 (FormFibre 0) (FormFibre 1) (V₁ := FormBundle D.toSevenManifold 0)
      (V₂ := FormBundle D.toSevenManifold 1)
      (fun w x => diracL D s x (TauCeti.mextDeriv (fun y => scalL D y (w y)) x)) :=
  (explT_muFun D o).ptComp (smoothHom_diracL D s)

end SolvOpsAux
end Existence
end EinsteinSmallDiameter
