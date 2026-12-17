import EinsteinSmallDiameter.Existence.SolvInstStepsSplit3Aux18
import EinsteinSmallDiameter.Existence.SolvInstStepsSplit3Aux19
import EinsteinSmallDiameter.Existence.SolvInstStepsSplit3Aux7
import EinsteinSmallDiameter.Existence.SolvInstStepsSplit3Aux10
import EinsteinSmallDiameter.Existence.SolvInstStepsSplitRegW

/-!
# `step3_R_est`, auxiliary file 9: integration by parts on `H¹`

With `Dst4 : H¹(Λ⁴) → L²(Λ³)`, `Dst5 : H¹(Λ⁵) → L²(Λ⁴)` the weak codifferentials (`LM.exists_Dst`) and
`dOp σ = Pσ + τ₀Θ'σ` the weak `d` of an `H¹` 3-form:
* `ibpA`: `⟪dσ, v⟫ = ⟪σ, d*v⟫` (`v ∈ H¹(Λ⁴)`);
* `ibpB`: `⟪dPσ, v⟫ = ⟪Pσ, d*v⟫` (`v ∈ H¹(Λ⁵)`);
* `ibpC`: `⟪dσ, d*v⟫ = 0` (`v ∈ H¹(Λ⁵)`);
* `ibpE1`, `ibpE2`: for a weak derivative `g = dζ` (`(ζ,g) ∈ E`): `⟪g, v⟫ = ⟪ζ, d*v⟫`, `⟪g, d*v⟫ = 0`.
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

open SolvOpsAux

/-- The inclusion `H¹(Λᵏ) → L²_φ(Λᵏ)`. -/
noncomputable def incLk (D : G2Datum) (k : ℕ) : HF D.toSevenManifold k 1 →L[ℝ] L2F D k :=
  (toL2 D k : _ →L[ℝ] L2F D k).comp ((formSCP D.toSevenManifold k).inclusion (by norm_num : (0 : ℝ) ≤ 1))

theorem incLk_smooth {D : G2Datum} (k : ℕ) (w : TauCeti.RoughForm 𝓘₇ D.M ℝ k)
    (hw : TauCeti.IsSmoothForm 𝓘₇ ∞ w) : incLk D k (smH D.toSevenManifold k 1 w) = smL D k w := by
  show toL2 D k ((formSCP D.toSevenManifold k).inclusion _ (smH D.toSevenManifold k 1 w)) = _
  rw [smH_incl (by norm_num) w hw]

variable {D : G2Datum} (O : SolvOps D)

/-- The weak `d` of an `H¹` 3-form: `Pσ + τ₀ Θ'σ`. -/
noncomputable def dOp : HF D.toSevenManifold 3 1 →L[ℝ] L2F D 4 :=
  (toL2 D 4 : _ →L[ℝ] L2F D 4).comp O.P + D.τ₀ • (thetaL2F D).comp (incLk D 3)

theorem dOp_smooth (w : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (hw : TauCeti.IsSmoothForm 𝓘₇ ∞ w) :
    dOp O (smH D.toSevenManifold 3 1 w) = smL D 4 (TauCeti.mextDeriv w) := by
  show toL2 D 4 (O.P (smH D.toSevenManifold 3 1 w)) +
    D.τ₀ • thetaL2F D (incLk D 3 (smH D.toSevenManifold 3 1 w)) = _
  rw [O.P_sm w hw, incLk_smooth 3 w hw]
  exact GrpE.P_add_theta_smooth w hw

/-- `smL` of the codifferential of a codifferential vanishes (`d*d* = 0`), degrees `5 → 4 → 3`. -/
theorem cdf_cdf_zero (χ : TauCeti.RoughForm 𝓘₇ D.M ℝ 5) (hχ : TauCeti.IsSmoothForm 𝓘₇ ∞ χ) :
    smL D 3 (cdf D (k := 3) (l := 3) (by norm_num) (cdf D (k := 4) (l := 2) (by norm_num) χ)) = 0 := by
  have hc := cdf_smooth D (k := 4) (l := 2) (by norm_num) χ hχ
  apply GrpE.eq_zero_of_smL_orth
  intro w hw
  have h1 := cdf_pair D (k := 3) (l := 3) (by norm_num) _ hc w hw
  have hdw : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mextDeriv w) := isSmoothForm_mextDeriv' hw
  have h2 := cdf_pair D (k := 4) (l := 2) (by norm_num) χ hχ _ hdw
  have h3 : TauCeti.mextDeriv (TauCeti.mextDeriv w) = 0 :=
    TauCeti.mextDeriv_mextDeriv _ (hw.of_le (by simp))
  rw [h3] at h2
  have h4 : smL D 5 (0 : TauCeti.RoughForm 𝓘₇ D.M ℝ 5) = 0 := by
    show toL2 D 5 (smH D.toSevenManifold 5 0 0) = 0
    rw [smH_zero]; exact map_zero _
  rw [h4, inner_zero_left] at h2
  rw [real_inner_comm, ← h1]
  exact h2.symm

section Ibp

variable (Dst4 : HF D.toSevenManifold 4 1 →L[ℝ] L2F D 3)
  (hD4 : ∀ χ : TauCeti.RoughForm 𝓘₇ D.M ℝ 4, TauCeti.IsSmoothForm 𝓘₇ ∞ χ →
    Dst4 (smH D.toSevenManifold 4 1 χ) = smL D 3 (cdf D (k := 3) (l := 3) (by norm_num) χ))
  (Dst5 : HF D.toSevenManifold 5 1 →L[ℝ] L2F D 4)
  (hD5 : ∀ χ : TauCeti.RoughForm 𝓘₇ D.M ℝ 5, TauCeti.IsSmoothForm 𝓘₇ ∞ χ →
    Dst5 (smH D.toSevenManifold 5 1 χ) = smL D 4 (cdf D (k := 4) (l := 2) (by norm_num) χ))

include hD4 in
theorem ibpA (σ : HF D.toSevenManifold 3 1) (v : HF D.toSevenManifold 4 1) :
    ⟪dOp O σ, incLk D 4 v⟫ = ⟪incLk D 3 σ, Dst4 v⟫ := by
  have hcl : IsClosed {v : HF D.toSevenManifold 4 1 | ⟪dOp O σ, incLk D 4 v⟫ = ⟪incLk D 3 σ, Dst4 v⟫} :=
    isClosed_eq (continuous_const.inner (incLk D 4).continuous)
      (continuous_const.inner Dst4.continuous)
  refine closure_minimal ?_ hcl (smH_dense D.toSevenManifold 4 1 v)
  rintro _ ⟨χ, hχ, rfl⟩
  show ⟪dOp O σ, incLk D 4 (smH D.toSevenManifold 4 1 χ)⟫ =
    ⟪incLk D 3 σ, Dst4 (smH D.toSevenManifold 4 1 χ)⟫
  rw [incLk_smooth 4 χ hχ, hD4 χ hχ]
  exact GrpE.weakd_H1 O σ χ _ (fun w hw => cdf_pair D (k := 3) (l := 3) (by norm_num) χ hχ w hw)

include hD5 in
theorem ibpB (σ : HF D.toSevenManifold 3 1) (v : HF D.toSevenManifold 5 1) :
    ⟪toL2 D 5 (O.dP σ), incLk D 5 v⟫ = ⟪toL2 D 4 (O.P σ), Dst5 v⟫ := by
  have hcl : IsClosed {v : HF D.toSevenManifold 5 1 |
      ⟪toL2 D 5 (O.dP σ), incLk D 5 v⟫ = ⟪toL2 D 4 (O.P σ), Dst5 v⟫} :=
    isClosed_eq (continuous_const.inner (incLk D 5).continuous)
      (continuous_const.inner Dst5.continuous)
  refine closure_minimal ?_ hcl (smH_dense D.toSevenManifold 5 1 v)
  rintro _ ⟨χ, hχ, rfl⟩
  show ⟪toL2 D 5 (O.dP σ), incLk D 5 (smH D.toSevenManifold 5 1 χ)⟫ =
    ⟪toL2 D 4 (O.P σ), Dst5 (smH D.toSevenManifold 5 1 χ)⟫
  rw [incLk_smooth 5 χ hχ, hD5 χ hχ]
  exact d4_codiff O (O.P σ) (O.dP σ) (d4_P O σ) χ _
    ⟨hχ, cdf_smooth D (k := 4) (l := 2) (by norm_num) χ hχ,
      fun w hw => cdf_pair D (k := 4) (l := 2) (by norm_num) χ hχ w hw⟩

include hD5 in
theorem ibpC (σ : HF D.toSevenManifold 3 1) (v : HF D.toSevenManifold 5 1) :
    ⟪dOp O σ, Dst5 v⟫ = 0 := by
  have hclv : ∀ σ : HF D.toSevenManifold 3 1, IsClosed {v : HF D.toSevenManifold 5 1 |
      ⟪dOp O σ, Dst5 v⟫ = 0} := fun σ =>
    isClosed_eq (continuous_const.inner Dst5.continuous) continuous_const
  have hsm : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 3, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      ∀ v : HF D.toSevenManifold 5 1, ⟪dOp O (smH D.toSevenManifold 3 1 w), Dst5 v⟫ = 0 := by
    intro w hw v
    refine closure_minimal ?_ (hclv _) (smH_dense D.toSevenManifold 5 1 v)
    rintro _ ⟨χ, hχ, rfl⟩
    show ⟪dOp O (smH D.toSevenManifold 3 1 w), Dst5 (smH D.toSevenManifold 5 1 χ)⟫ = 0
    rw [dOp_smooth O w hw, hD5 χ hχ]
    have hdw : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mextDeriv w) := isSmoothForm_mextDeriv' hw
    have h1 := cdf_pair D (k := 4) (l := 2) (by norm_num) χ hχ _ hdw
    have h3 : TauCeti.mextDeriv (TauCeti.mextDeriv w) = 0 :=
      TauCeti.mextDeriv_mextDeriv _ (hw.of_le (by simp))
    rw [h3] at h1
    have h4 : smL D 5 (0 : TauCeti.RoughForm 𝓘₇ D.M ℝ 5) = 0 := by
      show toL2 D 5 (smH D.toSevenManifold 5 0 0) = 0
      rw [smH_zero]; exact map_zero _
    rw [h4, inner_zero_left] at h1
    exact h1.symm
  have hcl : IsClosed {σ : HF D.toSevenManifold 3 1 | ⟪dOp O σ, Dst5 v⟫ = 0} :=
    isClosed_eq ((dOp O).continuous.inner continuous_const) continuous_const
  refine closure_minimal ?_ hcl (smH_dense D.toSevenManifold 3 1 σ)
  rintro _ ⟨w, hw, rfl⟩
  exact hsm w hw v

include hD4 in
theorem ibpE1 (ζ : L2F D 3) (g : L2F D 4)
    (hE : ∀ χ χ', IsCodiffK D 3 χ χ' → ⟪g, smL D 4 χ⟫ = ⟪ζ, smL D 3 χ'⟫)
    (v : HF D.toSevenManifold 4 1) : ⟪g, incLk D 4 v⟫ = ⟪ζ, Dst4 v⟫ := by
  have hcl : IsClosed {v : HF D.toSevenManifold 4 1 | ⟪g, incLk D 4 v⟫ = ⟪ζ, Dst4 v⟫} :=
    isClosed_eq (continuous_const.inner (incLk D 4).continuous) (continuous_const.inner Dst4.continuous)
  refine closure_minimal ?_ hcl (smH_dense D.toSevenManifold 4 1 v)
  rintro _ ⟨χ, hχ, rfl⟩
  show ⟪g, incLk D 4 (smH D.toSevenManifold 4 1 χ)⟫ = ⟪ζ, Dst4 (smH D.toSevenManifold 4 1 χ)⟫
  rw [incLk_smooth 4 χ hχ, hD4 χ hχ]
  exact hE χ _ ⟨hχ, cdf_smooth D (k := 3) (l := 3) (by norm_num) χ hχ,
    fun w hw => cdf_pair D (k := 3) (l := 3) (by norm_num) χ hχ w hw⟩

include hD5 in
theorem ibpE2 (ζ : L2F D 3) (g : L2F D 4)
    (hE : ∀ χ χ', IsCodiffK D 3 χ χ' → ⟪g, smL D 4 χ⟫ = ⟪ζ, smL D 3 χ'⟫)
    (v : HF D.toSevenManifold 5 1) : ⟪g, Dst5 v⟫ = 0 := by
  have hcl : IsClosed {v : HF D.toSevenManifold 5 1 | ⟪g, Dst5 v⟫ = 0} :=
    isClosed_eq (continuous_const.inner Dst5.continuous) continuous_const
  refine closure_minimal ?_ hcl (smH_dense D.toSevenManifold 5 1 v)
  rintro _ ⟨χ, hχ, rfl⟩
  show ⟪g, Dst5 (smH D.toSevenManifold 5 1 χ)⟫ = 0
  rw [hD5 χ hχ]
  have hc := cdf_smooth D (k := 4) (l := 2) (by norm_num) χ hχ
  have := hE _ _ ⟨hc, cdf_smooth D (k := 3) (l := 3) (by norm_num) _ hc,
    fun w hw => cdf_pair D (k := 3) (l := 3) (by norm_num) _ hc w hw⟩
  rw [this, cdf_cdf_zero χ hχ, inner_zero_right]

end Ibp

end LM
end Existence
end EinsteinSmallDiameter
