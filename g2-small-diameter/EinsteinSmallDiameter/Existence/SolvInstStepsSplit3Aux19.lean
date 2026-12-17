import EinsteinSmallDiameter.Existence.SolvInstStepsSplit3Aux10
import EinsteinSmallDiameter.Existence.SolvInstRegWAux4

/-!
# `step3_R_est`, auxiliary file 8: `K : H¹(Λ¹) → L²(Λ³)`, `v ↦ 𝔤(v♯)`

`LM.exists_Kg`: bounded `K` with `K [Z♭] = [𝔤Z]` for smooth `Z`.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set MeasureTheory

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace LM

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

variable {D : G2Datum}

set_option maxRecDepth 200000 in
theorem exists_Kg_aux (D : G2Datum) :
    ∃ (B : (x : D.M) → FormBundle D.toSevenManifold 1 x →L[ℝ] TangentSpace 𝓘₇ x)
      (T : HF D.toSevenManifold 1 1 →L[ℝ] HF D.toSevenManifold 3 0),
      (∀ x v, SolvOpsAux.flatL D x (B x v) = v) ∧
      ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 1, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
        T (smH D.toSevenManifold 1 1 w) = smH D.toSevenManifold 3 0 (D.gaugeMap (fun x => B x (w x))) := by
  obtain ⟨o, -⟩ := Assembly.exists_orientation D.φ D.smooth D.positive
  obtain ⟨B, hBs, hB⟩ := SolvOpsAux.smoothHom_inverse (SolvOpsAux.smoothHom_flatL D) (RegWA.flatL_bijective D)
  have h1 := (SolvOpsAux.isWeakOp_pt hBs).comp (SolvOpsAux.isWeakOp_gaugeMap D o)
  have h2 : SolvOpsAux.IsWeakOp 7 (FormFibre 1) (FormFibre 3) (SolvOpsAux.SmF D.toSevenManifold 1)
      (SolvOpsAux.SmF D.toSevenManifold 3) (((0 : ℕ) : ℝ) + (((0 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)))
      (fun w => D.gaugeMap (fun x => B x (w x))) := h1
  obtain ⟨T, hT⟩ := SolvOpsAux.exists_clm_form h2 (s := 1) (s' := 0) (by norm_num)
  exact ⟨B, T, hB, hT⟩

/-- **`K : H¹(Λ¹) → L²_φ(Λ³)`, `K [Z♭] = [𝔤Z]` for smooth `Z`.** -/
theorem exists_Kg (D : G2Datum) :
    ∃ K : HF D.toSevenManifold 1 1 →L[ℝ] L2F D 3, ∀ Z : (x : D.M) → TangentSpace 𝓘₇ x,
      SmoothVF D.toSevenManifold Z →
      K (smH D.toSevenManifold 1 1 (flatφ D.φ Z)) = smL D 3 (D.gaugeMap Z) := by
  obtain ⟨B, T, hB, hT⟩ := exists_Kg_aux D
  refine ⟨(toL2 D 3 : _ →L[ℝ] L2F D 3).comp T, fun Z hZ => ?_⟩
  have hfs : TauCeti.IsSmoothForm 𝓘₇ ∞ (flatφ D.φ Z) := slv_isSmoothForm_flatφ D Z hZ
  show toL2 D 3 (T _) = _
  rw [hT _ hfs]
  have : (fun x => B x (flatφ D.φ Z x)) = Z := by
    funext x
    apply SolvOpsAux.flatL_injective D x
    exact (hB x (flatφ D.φ Z x)).trans (SolvOpsAux.flatL_apply D Z x).symm
  rw [this]

variable (O : SolvOps D)

/-- Adjointness of `𝔤*` and `K` on `H¹ × H¹`. -/
theorem gauge_adj_K (K : HF D.toSevenManifold 1 1 →L[ℝ] L2F D 3)
    (hK : ∀ Z : (x : D.M) → TangentSpace 𝓘₇ x, SmoothVF D.toSevenManifold Z →
      K (smH D.toSevenManifold 1 1 (flatφ D.φ Z)) = smL D 3 (D.gaugeMap Z))
    (σ : HF D.toSevenManifold 3 1) (v : HF D.toSevenManifold 1 1) :
    ⟪toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) σ), K v⟫ =
      ⟪toL2 D 1 (O.gauge σ), toL2 D 1 ((formSCP D.toSevenManifold 1).inclusion (by norm_num) v)⟫ := by
  let L1 : HF D.toSevenManifold 1 1 →L[ℝ] L2F D 1 := (toL2 D 1 : _ →L[ℝ] L2F D 1).comp
    ((formSCP D.toSevenManifold 1).inclusion (by norm_num : (0 : ℝ) ≤ 1))
  have hcl : IsClosed {v : HF D.toSevenManifold 1 1 |
      ⟪toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) σ), K v⟫ =
        ⟪toL2 D 1 (O.gauge σ), L1 v⟫} :=
    isClosed_eq (continuous_const.inner K.continuous) (continuous_const.inner L1.continuous)
  refine closure_minimal ?_ hcl (smH_dense D.toSevenManifold 1 1 v)
  rintro _ ⟨χ, hχ, rfl⟩
  obtain ⟨Z, hZ, rfl⟩ := RegWA.exists_smooth_flat D χ hχ
  show _ = ⟪toL2 D 1 (O.gauge σ), toL2 D 1 ((formSCP D.toSevenManifold 1).inclusion (by norm_num)
    (smH D.toSevenManifold 1 1 (flatφ D.φ Z)))⟫
  rw [hK Z hZ, smH_incl (by norm_num) _ (slv_isSmoothForm_flatφ D Z hZ)]
  exact GrpE.gauge_adj_H1 O σ Z hZ

/-- `𝒮² ⟂ K(H¹)`. -/
theorem orth_K (K : HF D.toSevenManifold 1 1 →L[ℝ] L2F D 3)
    (hK : ∀ Z : (x : D.M) → TangentSpace 𝓘₇ x, SmoothVF D.toSevenManifold Z →
      K (smH D.toSevenManifold 1 1 (flatφ D.φ Z)) = smL D 3 (D.gaugeMap Z))
    (ζ : L2F D 3) (hζ : ζ ∈ Sig D) (v : HF D.toSevenManifold 1 1) : ⟪ζ, K v⟫ = 0 := by
  have hcl : IsClosed {v : HF D.toSevenManifold 1 1 | ⟪ζ, K v⟫ = 0} :=
    isClosed_eq (continuous_const.inner K.continuous) continuous_const
  refine closure_minimal ?_ hcl (smH_dense D.toSevenManifold 1 1 v)
  rintro _ ⟨χ, hχ, rfl⟩
  obtain ⟨Z, hZ, rfl⟩ := RegWA.exists_smooth_flat D χ hχ
  show ⟪ζ, K (smH D.toSevenManifold 1 1 (flatφ D.φ Z))⟫ = 0
  rw [hK Z hZ]
  exact hζ Z hZ

end LM
end Existence
end EinsteinSmallDiameter
