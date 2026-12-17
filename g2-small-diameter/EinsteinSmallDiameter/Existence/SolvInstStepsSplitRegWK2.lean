import EinsteinSmallDiameter.Existence.SolvInstStepsSplitRegWK1
import EinsteinSmallDiameter.Existence.SolvInstL2Forms

/-!
# `exists_codiffK`, helpers 2: Leibniz, Stokes and the codifferential in every degree

For `w ∈ Ωᵏ`, `ν ∈ Ωˡ` smooth with `k + l = 6`: `∫ topRatio d(w ∧ ν) = 0` and
`topRatio d(w ∧ ν) = ⟨dw, ⋆ν⟩ + (-1)ᵏ ⟨w, ⋆dν⟩`.  With `ν = ⋆χ` this gives
`⟪dw, χ⟫ = ⟪w, χ'⟫`, `χ' = (-1)^{k+1} ⋆ d ⋆ χ`.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set MeasureTheory

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace GrpRWK

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

theorem topRatio_add_smul (w : Alt 3) (X Y : Alt 7) (c : ℝ) :
    topRatio w (X + c • Y) = topRatio w X + c * topRatio w Y := by
  unfold topRatio
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  ring

/-- Pointwise Leibniz for `topRatio` of `d(α ∧ f)`, generic in the degrees `k + l + 1 = 7`. -/
theorem leib_top_gen {M : Type} [TopologicalSpace M] [ChartedSpace E7 M]
    [IsManifold 𝓘₇ ∞ M] {k l : ℕ} (hkl : k + l + 1 = 7) (w : Alt 3)
    (α : TauCeti.RoughForm 𝓘₇ M ℝ k) (f : TauCeti.RoughForm 𝓘₇ M ℝ l)
    (hα : TauCeti.IsSmoothForm 𝓘₇ ∞ α) (hf : TauCeti.IsSmoothForm 𝓘₇ ∞ f) (x : M) :
    topRatio w (SolvOpsAux.castDeg hkl
        (atPoint (k := k + l + 1) (TauCeti.mextDeriv (TauCeti.RoughForm.wedge α f)) x)) =
      innerKφ w (atPoint (k := k + 1) (TauCeti.mextDeriv α) x)
          (starφ w (show l + (k + 1) = Module.finrank ℝ E7 by rw [G2.finrank_E7.out]; omega)
            (atPoint (k := l) f x)) +
        (-1 : ℝ) ^ k * innerKφ w (atPoint (k := k) α x)
          (starφ w (show (l + 1) + k = Module.finrank ℝ E7 by rw [G2.finrank_E7.out]; omega)
            (atPoint (k := l + 1) (TauCeti.mextDeriv f) x)) := by
  have h := SolvJetAux.nj_leib_gen (k := k) (l := l) α f hα hf x _ _ _ _ _ rfl rfl rfl rfl rfl
  have h1 : k + 1 + l = 7 := by omega
  have h2 : k + (l + 1) = 7 := by omega
  have hX : SolvOpsAux.castDeg hkl
      (atPoint (k := k + l + 1) (TauCeti.mextDeriv (TauCeti.RoughForm.wedge α f)) x) =
      SolvOpsAux.castDeg h1 (ContinuousAlternatingMap.wedge (atPoint (k := k + 1) (TauCeti.mextDeriv α) x)
          (atPoint (k := l) f x)) +
        (-1 : ℝ) ^ k • SolvOpsAux.castDeg h2 (ContinuousAlternatingMap.wedge (atPoint (k := k) α x)
          (atPoint (k := l + 1) (TauCeti.mextDeriv f) x)) := by
    refine ContinuousAlternatingMap.ext fun (v : Fin 7 → E7) => ?_
    simp only [SolvOpsAux.castDeg_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply]
    exact h (v ∘ Fin.cast hkl)
  rw [hX, topRatio_add_smul, topRatio_wedge_gen w h1, topRatio_wedge_gen w h2]

/-- Stokes, generic degree: `∫ topRatio d β = 0` for a smooth `m`-form with `m + 1 = 7`. -/
theorem integral_gen (D : G2Datum) {m : ℕ} (hm : m + 1 = 7) (β : TauCeti.RoughForm 𝓘₇ D.M ℝ m)
    (hβ : TauCeti.IsSmoothForm 𝓘₇ ∞ β) :
    ∫ z, topRatio (atPoint (k := 3) D.φ z.ofWithMetric)
        (SolvOpsAux.castDeg hm (atPoint (k := m + 1) (TauCeti.mextDeriv β) z.ofWithMetric))
        ∂Models.normVol D = 0 := by
  have hm6 : m = 6 := by omega
  subst hm6
  have hc : ∀ γ : Alt (6 + 1), SolvOpsAux.castDeg hm γ = γ := fun γ => by
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [SolvOpsAux.castDeg_apply]; rfl
  simp only [hc]
  exact SolvJetAux.integral_topRatio_mextDeriv D β hβ

/-- **The formal codifferential in every degree** (`χ' = (-1)^{k+1} ⋆ d ⋆ χ`, Stokes for `d(w ∧ ⋆χ)`). -/
theorem codiffK_gen (D : G2Datum) {k l : ℕ} (hkl : k + l = 6)
    (χ : TauCeti.RoughForm 𝓘₇ D.M ℝ (k + 1)) (hχ : TauCeti.IsSmoothForm 𝓘₇ ∞ χ) :
    ∃ χ' : TauCeti.RoughForm 𝓘₇ D.M ℝ k, TauCeti.IsSmoothForm 𝓘₇ ∞ χ' ∧
      ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ k, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
        ⟪smL D (k + 1) (TauCeti.mextDeriv w), smL D (k + 1) χ⟫ = ⟪smL D k w, smL D k χ'⟫ := by
  have h1 : (k + 1) + l = 7 := by omega
  have h2 : (l + 1) + k = 7 := by omega
  have hF1 : (k + 1) + l = Module.finrank ℝ E7 := by rw [G2.finrank_E7.out]; exact h1
  have hF1' : l + (k + 1) = Module.finrank ℝ E7 := by rw [G2.finrank_E7.out]; omega
  have hF2 : (l + 1) + k = Module.finrank ℝ E7 := by rw [G2.finrank_E7.out]; exact h2
  let ν : TauCeti.RoughForm 𝓘₇ D.M ℝ l := fun x => starφ (D.φ x) hF1 (χ x)
  have hν : TauCeti.IsSmoothForm 𝓘₇ ∞ ν :=
    SolvOpsAux.isSmoothForm_starLg D (a := k + 1) (b := l) h1 χ hχ
  have hdν : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mextDeriv ν) := SolvOpsAux.isSmoothForm_mextDeriv' hν
  let χ0 : TauCeti.RoughForm 𝓘₇ D.M ℝ k := fun x =>
    starφ (D.φ x) hF2 (atPoint (k := l + 1) (TauCeti.mextDeriv ν) x)
  have hχ0 : TauCeti.IsSmoothForm 𝓘₇ ∞ χ0 :=
    SolvOpsAux.isSmoothForm_starLg D (a := l + 1) (b := k) h2 _ hdν
  let χ' : TauCeti.RoughForm 𝓘₇ D.M ℝ k := ((-1 : ℝ) ^ (k + 1)) • χ0
  have hχ' : TauCeti.IsSmoothForm 𝓘₇ ∞ χ' := hχ0.smul _
  refine ⟨χ', hχ', fun w hw => ?_⟩
  have hdw : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mextDeriv w) := SolvOpsAux.isSmoothForm_mextDeriv' hw
  rw [inner_smL D _ _ hdw hχ, inner_smL D _ _ hw hχ']
  have h0 := integral_gen D (m := k + l) (by omega) (TauCeti.RoughForm.wedge w ν) (hw.wedge hν)
  have e : ∀ z : TauCeti.WithMetric (Assembly.formMetric D),
      topRatio (atPoint (k := 3) D.φ z.ofWithMetric)
        (SolvOpsAux.castDeg (show k + l + 1 = 7 by omega)
          (atPoint (k := k + l + 1) (TauCeti.mextDeriv (TauCeti.RoughForm.wedge w ν)) z.ofWithMetric)) =
      pairK D (TauCeti.mextDeriv w) χ z - pairK D w χ' z := by
    intro z
    rw [leib_top_gen (show k + l + 1 = 7 by omega) _ w ν hw hν]
    have hs : starφ (D.φ z.ofWithMetric) hF1' (ν z.ofWithMetric) = χ z.ofWithMetric :=
      starφ_starφ_gen _ hF1 hF1' _
    have hc : pairK D w χ' z = (-1 : ℝ) ^ (k + 1) * innerKφ (D.φ z.ofWithMetric) (w z.ofWithMetric)
        (starφ (D.φ z.ofWithMetric) hF2 ((TauCeti.mextDeriv ν) z.ofWithMetric)) :=
      L2FormsAux.innerKφ_smul_right _ _ _ _
    simp only [atPoint]
    rw [hs, hc]
    show _ + _ = innerKφ _ _ _ - _
    ring
  simp only [e] at h0
  rw [integral_sub (pairK_integrable D _ _ hdw hχ) (pairK_integrable D _ _ hw hχ')] at h0
  exact sub_eq_zero.mp h0

end GrpRWK
end Existence
end EinsteinSmallDiameter
