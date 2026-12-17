import EinsteinSmallDiameter.Existence.SolvInstStepsSplitRegWK2
import EinsteinSmallDiameter.Existence.SolvInstStepsSplit3Aux1
import EinsteinSmallDiameter.Existence.SolvInstOpsAux2

/-!
# `step3_R_est`, auxiliary file 7: the codifferential `d*` as a bounded `H¹ → L²` operator, every degree

`LM.cdf`: the explicit formal codifferential `χ' = (-1)^{k+1} ⋆ d ⋆ χ` (the one built in `GrpRWK.codiffK_gen`);
`LM.cdf_pair`: `⟪dw, χ⟫ = ⟪w, cdf χ⟫` on smooth forms; `LM.exists_Dst`: `T : H¹(Λ^{k+1}) → L²(Λ^k)` bounded with
`T [χ] = [cdf χ]` on smooth `χ` (weak operator `pt ⋆ ∘ d ∘ pt ⋆`).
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

variable (D : G2Datum)

/-- `χ' = (-1)^{k+1} ⋆ d ⋆ χ` for a `(k+1)`-form `χ` (`k + l = 6`). -/
noncomputable def cdf {k l : ℕ} (hkl : k + l = 6) (χ : TauCeti.RoughForm 𝓘₇ D.M ℝ (k + 1)) :
    TauCeti.RoughForm 𝓘₇ D.M ℝ k :=
  fun x => ((-1 : ℝ) ^ (k + 1)) • starφ (D.φ x)
    (show (l + 1) + k = Module.finrank ℝ E7 by rw [G2.finrank_E7.out]; omega)
    (atPoint (k := l + 1) (TauCeti.mextDeriv (fun y => starφ (D.φ y)
      (show (k + 1) + l = Module.finrank ℝ E7 by rw [G2.finrank_E7.out]; omega) (χ y) :
        TauCeti.RoughForm 𝓘₇ D.M ℝ l)) x)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 200000 in
theorem cdf_smooth {k l : ℕ} (hkl : k + l = 6) (χ : TauCeti.RoughForm 𝓘₇ D.M ℝ (k + 1))
    (hχ : TauCeti.IsSmoothForm 𝓘₇ ∞ χ) : TauCeti.IsSmoothForm 𝓘₇ ∞ (cdf D hkl χ) := by
  have h1 : (k + 1) + l = 7 := by omega
  have h2 : (l + 1) + k = 7 := by omega
  let ν : TauCeti.RoughForm 𝓘₇ D.M ℝ l := fun x => starφ (D.φ x)
    (show (k + 1) + l = Module.finrank ℝ E7 by rw [G2.finrank_E7.out]; omega) (χ x)
  have hν : TauCeti.IsSmoothForm 𝓘₇ ∞ ν :=
    SolvOpsAux.isSmoothForm_starLg D (a := k + 1) (b := l) h1 χ hχ
  have hdν : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mextDeriv ν) := SolvOpsAux.isSmoothForm_mextDeriv' hν
  have h0 : TauCeti.IsSmoothForm 𝓘₇ ∞ (show TauCeti.RoughForm 𝓘₇ D.M ℝ k from fun x => starφ (D.φ x)
      (show (l + 1) + k = Module.finrank ℝ E7 by rw [G2.finrank_E7.out]; omega)
      (atPoint (k := l + 1) (TauCeti.mextDeriv ν) x)) :=
    SolvOpsAux.isSmoothForm_starLg D (a := l + 1) (b := k) h2 _ hdν
  exact h0.smul ((-1 : ℝ) ^ (k + 1))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 200000 in
/-- **Stokes pairing for `cdf`:** `⟪dw, χ⟫ = ⟪w, cdf χ⟫` on smooth forms (proof of `GrpRWK.codiffK_gen`). -/
theorem cdf_pair {k l : ℕ} (hkl : k + l = 6) (χ : TauCeti.RoughForm 𝓘₇ D.M ℝ (k + 1))
    (hχ : TauCeti.IsSmoothForm 𝓘₇ ∞ χ) (w : TauCeti.RoughForm 𝓘₇ D.M ℝ k)
    (hw : TauCeti.IsSmoothForm 𝓘₇ ∞ w) :
    ⟪smL D (k + 1) (TauCeti.mextDeriv w), smL D (k + 1) χ⟫ = ⟪smL D k w, smL D k (cdf D hkl χ)⟫ := by
  have h1 : (k + 1) + l = 7 := by omega
  have h2 : (l + 1) + k = 7 := by omega
  have hF1 : (k + 1) + l = Module.finrank ℝ E7 := by rw [G2.finrank_E7.out]; exact h1
  have hF1' : l + (k + 1) = Module.finrank ℝ E7 := by rw [G2.finrank_E7.out]; omega
  have hF2 : (l + 1) + k = Module.finrank ℝ E7 := by rw [G2.finrank_E7.out]; exact h2
  let ν : TauCeti.RoughForm 𝓘₇ D.M ℝ l := fun x => starφ (D.φ x) hF1 (χ x)
  have hν : TauCeti.IsSmoothForm 𝓘₇ ∞ ν :=
    SolvOpsAux.isSmoothForm_starLg D (a := k + 1) (b := l) h1 χ hχ
  have hdν : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mextDeriv ν) := SolvOpsAux.isSmoothForm_mextDeriv' hν
  have hχ' := cdf_smooth D hkl χ hχ
  have hdw : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mextDeriv w) := SolvOpsAux.isSmoothForm_mextDeriv' hw
  rw [inner_smL D _ _ hdw hχ, inner_smL D _ _ hw hχ']
  have h0 := GrpRWK.integral_gen D (m := k + l) (by omega) (TauCeti.RoughForm.wedge w ν) (hw.wedge hν)
  have e : ∀ z : TauCeti.WithMetric (Assembly.formMetric D),
      topRatio (atPoint (k := 3) D.φ z.ofWithMetric)
        (SolvOpsAux.castDeg (show k + l + 1 = 7 by omega)
          (atPoint (k := k + l + 1) (TauCeti.mextDeriv (TauCeti.RoughForm.wedge w ν)) z.ofWithMetric)) =
      pairK D (TauCeti.mextDeriv w) χ z - pairK D w (cdf D hkl χ) z := by
    intro z
    rw [GrpRWK.leib_top_gen (show k + l + 1 = 7 by omega) _ w ν hw hν]
    have hs : starφ (D.φ z.ofWithMetric) hF1' (ν z.ofWithMetric) = χ z.ofWithMetric :=
      GrpRWK.starφ_starφ_gen _ hF1 hF1' _
    have hc : pairK D w (cdf D hkl χ) z = (-1 : ℝ) ^ (k + 1) * innerKφ (D.φ z.ofWithMetric) (w z.ofWithMetric)
        (starφ (D.φ z.ofWithMetric) hF2 ((TauCeti.mextDeriv ν) z.ofWithMetric)) :=
      L2FormsAux.innerKφ_smul_right _ _ _ _
    simp only [atPoint]
    rw [hs, hc]
    show _ + _ = innerKφ _ _ _ - _
    ring
  simp only [e] at h0
  rw [integral_sub (pairK_integrable D _ _ hdw hχ) (pairK_integrable D _ _ hw hχ')] at h0
  exact sub_eq_zero.mp h0

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 200000 in
/-- Weak form of `cdf`, order `0 + 1 + 0`. -/
theorem isWeakOp_cdf (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7)) {k l : ℕ} (hkl : k + l = 6) :
    SolvOpsAux.IsWeakOp 7 (FormFibre (k + 1)) (FormFibre k) (SolvOpsAux.SmF D.toSevenManifold (k + 1))
      (SolvOpsAux.SmF D.toSevenManifold k) (((0 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + ((0 : ℕ) : ℝ))
      (cdf D hkl) := by
  have h1 : (k + 1) + l = 7 := by omega
  have h2 : (l + 1) + k = 7 := by omega
  have hs1 := SolvOpsAux.isWeakOp_pt (SolvOpsAux.smoothHom_starLg D (a := k + 1) (b := l) h1)
  have hd := SolvOpsAux.isWeakOp_d (D := D.toSevenManifold) o (k := l) (by omega)
  have hs2 := SolvOpsAux.isWeakOp_pt (SolvOpsAux.smoothHom_starLg D (a := l + 1) (b := k) h2)
  have hall := ((hs1.comp hd).comp hs2)
  have hsm := hall.smul ((-1 : ℝ) ^ (k + 1)) (SolvOpsAux.smF_smul _)
  refine hsm.congr fun w hw => ?_
  funext x
  rfl

/-- **`d*` as a bounded operator `H¹(Λ^{k+1}) → L²_φ(Λᵏ)`**, equal to `[cdf χ]` on smooth `χ`. -/
theorem exists_Dst {k l : ℕ} (hkl : k + l = 6) :
    ∃ T : HF D.toSevenManifold (k + 1) 1 →L[ℝ] L2F D k, ∀ χ : TauCeti.RoughForm 𝓘₇ D.M ℝ (k + 1),
      TauCeti.IsSmoothForm 𝓘₇ ∞ χ → T (smH D.toSevenManifold (k + 1) 1 χ) = smL D k (cdf D hkl χ) := by
  obtain ⟨o, -⟩ := Assembly.exists_orientation D.φ D.smooth D.positive
  obtain ⟨T, hT⟩ := SolvOpsAux.exists_clm_form (isWeakOp_cdf D o hkl) (s := 1) (s' := 0) (by norm_num)
  exact ⟨(toL2 D k : _ →L[ℝ] L2F D k).comp T, fun χ hχ => by
    show toL2 D k (T _) = _
    rw [hT χ hχ]⟩


end LM
end Existence
end EinsteinSmallDiameter
