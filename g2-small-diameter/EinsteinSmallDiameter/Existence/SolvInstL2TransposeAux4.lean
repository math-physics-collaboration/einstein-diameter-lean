import EinsteinSmallDiameter.Existence.SolvInstL2TransposeAux3

/-!
# Helpers for `l2_transpose` (part 4): the test section `ψ`
-/

open scoped Manifold ContDiff
open Bundle TauCeti MeasureTheory

set_option warn.classDefReducibility false

namespace EinsteinSmallDiameter
namespace Existence
namespace L2TAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

/-- The linear map `om ↦ c ⟨om, w'⟩_{g_φ} ν(vol_{g_φ})` on the fibre. -/
noncomputable def psiLin (D : G2Datum) (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7)) {k : ℕ}
    (w' : TauCeti.RoughForm 𝓘₇ D.M ℝ k) (c : ℝ) (x : D.M) :
    FormBundle D.toSevenManifold k x →ₗ[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x where
  toFun om := (c * innerKφ (D.φ x) om (w' x)) • SolvOpsAux.nuC o x (volG D o x)
  map_add' om om' := by
    have h : innerKφ (D.φ x) (om + om') (w' x) =
        innerKφ (D.φ x) om (w' x) + innerKφ (D.φ x) om' (w' x) :=
      L2FormsAux.innerKφ_add_left _ _ _ _
    rw [h, mul_add, add_smul]
  map_smul' r om := by
    have h : innerKφ (D.φ x) (r • om) (w' x) = r * innerKφ (D.φ x) om (w' x) :=
      L2FormsAux.innerKφ_smul_left _ _ _ _
    rw [h]
    simp only [RingHom.id_apply, smul_smul]
    congr 1; ring

/-- The test section (as a family of continuous linear maps). -/
noncomputable def psiSec (D : G2Datum) (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7)) {k : ℕ}
    (w' : TauCeti.RoughForm 𝓘₇ D.M ℝ k) (c : ℝ) (x : D.M) :
    TestBundle D.toSevenManifold k x :=
  LinearMap.toContinuousLinearMap (E := FormBundle D.toSevenManifold k x) (psiLin D o w' c x)

theorem psiSec_apply (D : G2Datum) (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7)) {k : ℕ}
    (w' : TauCeti.RoughForm 𝓘₇ D.M ℝ k) (c : ℝ) (x : D.M)
    (om : FormBundle D.toSevenManifold k x) :
    psiSec D o w' c x om = (c * innerKφ (D.φ x) om (w' x)) • SolvOpsAux.nuC o x (volG D o x) := rfl

theorem psiSec_smooth (D : G2Datum) (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7)) {k : ℕ}
    (w' : TauCeti.RoughForm 𝓘₇ D.M ℝ k) (hw' : TauCeti.IsSmoothForm 𝓘₇ ∞ w') (c : ℝ) :
    SolvOpsAux.SmoothHom (V₁ := FormBundle D.toSevenManifold k) (V₂ := fun x => DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x)
      7 (FormFibre k) ℝ (psiSec D o w' c) := by
  refine SolvOpsAux.smoothHom_of_forall _ fun u hu => ?_
  have hu' : TauCeti.IsSmoothForm 𝓘₇ ∞ (show TauCeti.RoughForm 𝓘₇ D.M ℝ k from fun x => u x) :=
    (SolvOpsAux.mem_SmF_iff (D := D.toSevenManifold) (fun x => u x)).1 hu
  have hf := contMDiff_innerKφ_forms D (fun x => u x) w' hu' hw'
  have hv := volG_smooth D o
  have hs : TauCeti.IsSmoothForm 𝓘₇ ∞ (show TauCeti.RoughForm 𝓘₇ D.M ℝ 7 from
      fun x => (c * innerKφ (D.φ x) (u x) (w' x)) • volG D o x) :=
    hv.fun_smul (contMDiff_const.mul hf)
  have hm := (SolvOpsAux.nuC_smooth o).apply_mem
    ((SolvOpsAux.mem_SmF_iff (D := D.toSevenManifold) _).2 hs)
  convert hm using 2
  rw [psiSec_apply]
  exact (map_smul _ _ _).symm

end L2TAux
end Existence
end EinsteinSmallDiameter
