import EinsteinSmallDiameter.Existence.SolvInstOpsAux3

/-!
# Derivations of the lemmas `solvOps_d4`, `solvOps_gmap`, `solvOps_gmap2`

Derived from the generic layer `SolvInstOpsAux.lean`/`SolvInstOpsAux2.lean`.
* `intL`, `smoothHom_intL`: interior product with a fixed smooth form as a smooth bundle map `TM → Λᵏ`;
* `isWeakOp_gaugeMap`: `Z ↦ L_Zφ = d(ι_Zφ) + ι_Z dφ` has a weak form of order `1`.
-/

open scoped Manifold ContDiff
open Bundle TauCeti

set_option warn.classDefReducibility false

namespace EinsteinSmallDiameter
namespace Existence
namespace SolvOpsAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

variable (D : G2Datum)

/-- Interior product with a fixed form: the bundle map `TM → Λᵏ`, `Z ↦ ι_Z om`. -/
noncomputable def intL {k : ℕ} (om : TauCeti.RoughForm 𝓘₇ D.M ℝ (k + 1)) (x : D.M) :
    TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] FormBundle D.toSevenManifold k x :=
  (ContinuousAlternatingMap.curryLeft (E := CoordinateSpace 7) (F := ℝ) (n := k)
    (show FormFibre (k + 1) from om x) : CoordinateSpace 7 →L[ℝ] FormFibre k)

/-- **Proved** (Tau Ceti `IsSmoothForm.interior`). `intL om` is a smooth bundle map for smooth `om`. -/
theorem smoothHom_intL {k : ℕ} (om : TauCeti.RoughForm 𝓘₇ D.M ℝ (k + 1))
    (hom : TauCeti.IsSmoothForm 𝓘₇ ∞ om) :
    SmoothHom 7 (CoordinateSpace 7) (FormFibre k) (intL D om) :=
  smoothHom_vec (D := D.toSevenManifold) (intL D om) fun V hV =>
    (hom.interior hV : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.RoughForm.interior V om))

/-- `𝔤_φ V = d(ι_V φ) + ι_V dφ` in terms of `intL`. -/
theorem gaugeMap_eq (V : (x : D.M) → TangentSpace 𝓘₇ x) :
    D.gaugeMap V = fun x => (TauCeti.mextDeriv (fun y => intL D D.φ y (V y))) x +
      intL D (TauCeti.mextDeriv D.φ) x (V x) := rfl

/-- `V ↦ 𝔤_φ V = d(ι_Vφ) + ι_V dφ` has a weak form of order
`0 + 1` (`d ∘ intL` plus `intL`). -/
theorem isWeakOp_gaugeMap (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7)) :
    IsWeakOp 7 (CoordinateSpace 7) (FormFibre 3) (SmVF D.toSevenManifold) (SmF D.toSevenManifold 3)
      (((0 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) (fun V => D.gaugeMap V) := by
  have hφ := D.smooth
  have h1 := (isWeakOp_pt (smoothHom_intL D D.φ hφ)).comp
    (isWeakOp_d (D := D.toSevenManifold) o (k := 2) (by norm_num))
  have h2 := (isWeakOp_pt (smoothHom_intL D (TauCeti.mextDeriv D.φ) (isSmoothForm_mextDeriv' hφ))).mono
    (r' := ((0 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) (by norm_num)
  have hsum := IsWeakOp.add smF_locInt smF_add h1 h2
  refine hsum.congr fun V _ => ?_
  funext x
  exact (congrFun (gaugeMap_eq D (fun y => show TangentSpace 𝓘₇ y from V y)) x).symm

/-- The statement of `solvOps_gmap`. -/
theorem solvOps_gmap_derived : ∃ g : HVF D.toSevenManifold 1 →L[ℝ] HF D.toSevenManifold 3 0,
    ∀ V, SmoothVF D.toSevenManifold V → g (smV _ 1 V) = smH _ 3 0 (D.gaugeMap V) := by
  obtain ⟨o, -⟩ := Assembly.exists_orientation D.φ D.smooth D.positive
  obtain ⟨T, hT⟩ := exists_clm_vec (isWeakOp_gaugeMap D o) (s := 1) (s' := 0) (by norm_num)
  exact ⟨T, fun V hV => hT V hV⟩

/-- The statement of `solvOps_gmap2`. -/
theorem solvOps_gmap2_derived : ∃ g : HVF D.toSevenManifold 2 →L[ℝ] HF D.toSevenManifold 3 1,
    ∀ V, SmoothVF D.toSevenManifold V → g (smV _ 2 V) = smH _ 3 1 (D.gaugeMap V) := by
  obtain ⟨o, -⟩ := Assembly.exists_orientation D.φ D.smooth D.positive
  obtain ⟨T, hT⟩ := exists_clm_vec (isWeakOp_gaugeMap D o) (s := 2) (s' := 1) (by norm_num)
  exact ⟨T, fun V hV => hT V hV⟩

/-- The statement of `solvOps_d4` (`d : L² → H⁻¹`, order 1). -/
theorem solvOps_d4_derived (D : G2Datum) :
    ∃ d4 : HF D.toSevenManifold 4 0 →L[ℝ] HF D.toSevenManifold 5 (-1),
    ∀ f, TauCeti.IsSmoothForm 𝓘₇ ∞ f →
      d4 (smH _ 4 0 f) = smH _ 5 (-1) (TauCeti.mextDeriv f) := by
  obtain ⟨o, -⟩ := Assembly.exists_orientation D.φ D.smooth D.positive
  have hd := isWeakOp_d (D := D.toSevenManifold) o (k := 4) (by norm_num)
  obtain ⟨T, hT⟩ := exists_clm_form hd (s := 0) (s' := -1) (by norm_num)
  exact ⟨T, fun w hw => hT w hw⟩

end SolvOpsAux
end Existence
end EinsteinSmallDiameter
