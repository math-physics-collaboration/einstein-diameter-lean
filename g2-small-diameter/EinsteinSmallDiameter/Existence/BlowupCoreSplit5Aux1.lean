import EinsteinSmallDiameter.Existence.BlowupCoreSplit4
import EinsteinSmallDiameter.Existence.ChartSystem
/-!
# Helpers for `BlowupCoreSplit5`: scaling `φ ↦ c³φ` of the pointwise operators (`starφ`, `opTφ`,
`inner2φ`, `inner3φ`, `DΘ`) and of the gauge functional. Naming: `bcs5a_*`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set
namespace EinsteinSmallDiameter
namespace Existence
open Models Construction
local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem bcs5a_Spull {c : ℝ} (hc : c ≠ 0) {k : ℕ} (x : Alt k) :
    pullAlt ((csnSc (ContinuousLinearEquiv.refl ℝ E7) hc : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) x =
      c ^ k • x := by
  rw [csn_pullAlt_Sc]
  have : ((ContinuousLinearEquiv.refl ℝ E7 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) =
      ContinuousLinearMap.id ℝ E7 := rfl
  rw [this, pullAlt_id]

theorem bcs5a_starφ {w : Alt 3} (hw : IsPositive w) {c : ℝ} (hc : c ≠ 0) {k l : ℕ}
    (hkl : k + l = Module.finrank ℝ E7) (β : Alt k) :
    starφ (c ^ 3 • w) hkl β = (c ^ l * (c ^ k)⁻¹) • starφ w hkl β := by
  have h := csn_starφ_pullAlt hw (csnSc (ContinuousLinearEquiv.refl ℝ E7) hc) hkl β
  rw [bcs5a_Spull hc w, bcs5a_Spull hc β, bcs5a_Spull hc (starφ w hkl β),
    csn_starφ_smul] at h
  have hk : c ^ k ≠ 0 := pow_ne_zero _ hc
  have h2 := congrArg (fun z => (c ^ k)⁻¹ • z) h
  simp only [smul_smul, inv_mul_cancel₀ hk, one_smul] at h2
  rw [h2, mul_comm]

theorem bcs5a_opT_smul (a : ℝ) (x : Alt 3) : opT (a • x) = a • opT x := by
  unfold opT
  rw [pi1_smul, smul_sub, smul_comm]

theorem bcs5a_opTφ_smul (w : Alt 3) (a : ℝ) (η : Alt 3) : opTφ w (a • η) = a • opTφ w η := by
  unfold opTφ transport3
  rw [csn_pullAlt_smul', bcs5a_opT_smul, csn_pullAlt_smul']

theorem bcs5a_opTφ {w : Alt 3} (hw : IsPositive w) {c : ℝ} (hc : c ≠ 0) (η : Alt 3) :
    opTφ (c ^ 3 • w) η = opTφ w η := by
  have h := csn_opTφ_pullAlt hw (csnSc (ContinuousLinearEquiv.refl ℝ E7) hc) η
  rw [bcs5a_Spull hc w, bcs5a_Spull hc η, bcs5a_Spull hc (opTφ w η), bcs5a_opTφ_smul] at h
  exact smul_right_injective _ (pow_ne_zero 3 hc) h

theorem bcs5a_inner2φ {w : Alt 3} (hw : IsPositive w) {c : ℝ} (hc : c ≠ 0) (α β : Alt 2) :
    inner2φ (c ^ 3 • w) α β = (c ^ 4)⁻¹ * inner2φ w α β := by
  have h := csn_inner2φ_pullAlt hw (csnSc (ContinuousLinearEquiv.refl ℝ E7) hc) α β
  rw [bcs5a_Spull hc w, bcs5a_Spull hc α, bcs5a_Spull hc β, csn_inner2φ_smul_left,
    csn_inner2φ_smul_right] at h
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  field_simp
  field_simp at h
  linarith

theorem bcs5a_inner3φ {w : Alt 3} (hw : IsPositive w) {c : ℝ} (hc : c ≠ 0) (α β : Alt 3) :
    inner3φ (c ^ 3 • w) α β = (c ^ 6)⁻¹ * inner3φ w α β := by
  have h := csn_inner3φ_pullAlt hw (csnSc (ContinuousLinearEquiv.refl ℝ E7) hc) α β
  rw [bcs5a_Spull hc w, bcs5a_Spull hc α, bcs5a_Spull hc β, csn_inner3φ_smul_left,
    csn_inner3φ_smul_right] at h
  have hc2 : c ^ 3 ≠ 0 := pow_ne_zero 3 hc
  field_simp
  field_simp at h
  linarith

theorem bcs5a_fderivTheta {w : Alt 3} (hw : IsPositive w) {c : ℝ} (hc : c ≠ 0) (η : Alt 3) :
    (fderiv ℝ Theta (c ^ 3 • w) η : Alt 4) = c • (fderiv ℝ Theta w η : Alt 4) := by
  have h := fderiv_Theta_pullAlt hw (csnSc (ContinuousLinearEquiv.refl ℝ E7) hc) η
  rw [bcs5a_Spull hc w, bcs5a_Spull hc η, bcs5a_Spull hc (fderiv ℝ Theta w η : Alt 4),
    map_smul] at h
  have h2 := congrArg (fun z => (c ^ 3)⁻¹ • z) h
  have hk : c ^ 3 ≠ 0 := pow_ne_zero 3 hc
  simp only [smul_smul, inv_mul_cancel₀ hk, one_smul] at h2
  rw [h2]
  congr 1
  field_simp

section gaugeScale
variable {N : Type} [TopologicalSpace N] [ChartedSpace E7 N]

theorem bcs5a_mextDeriv_smul {k : ℕ} (c : ℝ) (u : TauCeti.RoughForm 𝓘₇ N ℝ k) :
    TauCeti.mextDeriv (fun q => c • u q) = fun q => c • atPoint (k := k + 1) (TauCeti.mextDeriv u) q := by
  have : (fun q => c • u q) = c • u := rfl
  rw [this, TauCeti.mextDeriv_smul]
  rfl

theorem bcs5a_codiff3 (φ η : TauCeti.RoughForm 𝓘₇ N ℝ 3) (hpos : ∀ q, IsPositive (φ q)) {c : ℝ}
    (hc : c ≠ 0) (x : N) :
    codiff3 (fun q => c ^ 3 • φ q) η x =
      (c ^ 2 * (c ^ 5)⁻¹ * (c ^ 4 * (c ^ 3)⁻¹)) • codiff3 φ η x := by
  have hf : (fun y => starφ (c ^ 3 • φ y) three_add_four (η y)) =
      fun y => (c ^ 4 * (c ^ 3)⁻¹) • starφ (φ y) three_add_four (η y) :=
    funext fun y => bcs5a_starφ (hpos y) hc three_add_four (η y)
  have hm := bcs5a_mextDeriv_smul (N := N) (k := 4) (c ^ 4 * (c ^ 3)⁻¹)
    (fun y => starφ (φ y) three_add_four (η y))
  have key : atPoint (k := 5) (TauCeti.mextDeriv
      (fun y => starφ (c ^ 3 • atPoint (k := 3) φ y) three_add_four (atPoint (k := 3) η y))) x =
      (c ^ 4 * (c ^ 3)⁻¹) • atPoint (k := 5) (TauCeti.mextDeriv
        (fun y => starφ (atPoint (k := 3) φ y) three_add_four (atPoint (k := 3) η y))) x := by
    exact (congrArg (fun f : N → Alt 4 => atPoint (k := 5) (TauCeti.mextDeriv f) x) hf).trans
      (congrFun hm x)
  show -(starφ (c ^ 3 • atPoint (k := 3) φ x) five_add_two (atPoint (k := 5) (TauCeti.mextDeriv
      (fun y => starφ (c ^ 3 • atPoint (k := 3) φ y) three_add_four (atPoint (k := 3) η y))) x)) =
    (c ^ 2 * (c ^ 5)⁻¹ * (c ^ 4 * (c ^ 3)⁻¹)) • -(starφ (atPoint (k := 3) φ x) five_add_two
      (atPoint (k := 5) (TauCeti.mextDeriv
        (fun y => starφ (atPoint (k := 3) φ y) three_add_four (atPoint (k := 3) η y))) x))
  rw [key, csn_starφ_smul, bcs5a_starφ (w := atPoint (k := 3) φ x) (hpos x) hc, smul_neg, smul_smul, mul_comm (c ^ 4 * (c ^ 3)⁻¹)]

theorem bcs5a_gauge_alg {w : Alt 3} (hw : IsPositive w) {c : ℝ} (hc : c ≠ 0) (Ω : Alt 4)
    (κ : Alt 2) (η : Alt 3) (Z : E7) :
    inner2φ (c ^ 3 • w) ((c ^ 3 • w).curryLeft Z)
        ((c ^ 2 * (c ^ 5)⁻¹ * (c ^ 4 * (c ^ 3)⁻¹)) • κ) +
      inner3φ (c ^ 3 • w) ((c ^ 3 • Ω).curryLeft Z) η =
    (c ^ 3)⁻¹ * (inner2φ w (w.curryLeft Z) κ + inner3φ w (Ω.curryLeft Z) η) := by
  rw [csn_curryLeft_smul, csn_curryLeft_smul, csn_inner2φ_smul_right, csn_inner2φ_smul_left,
    csn_inner3φ_smul_left, bcs5a_inner2φ hw hc, bcs5a_inner3φ hw hc]
  have h1 : c ^ 3 ≠ 0 := pow_ne_zero 3 hc
  field_simp

theorem bcs5a_gaugeFun (φ η : TauCeti.RoughForm 𝓘₇ N ℝ 3) (hpos : ∀ q, IsPositive (φ q)) {c : ℝ}
    (hc : c ≠ 0) (x : N) (Z : E7) :
    gaugeFun (fun q => c ^ 3 • φ q) η x Z = (c ^ 3)⁻¹ * gaugeFun φ η x Z := by
  have hm := bcs5a_mextDeriv_smul (N := N) (k := 3) (c ^ 3) φ
  have hm' : atPoint (k := 4) (TauCeti.mextDeriv (fun q => c ^ 3 • φ q)) x =
      c ^ 3 • atPoint (k := 4) (TauCeti.mextDeriv φ) x := congrFun hm x
  unfold gaugeFun
  rw [hm', bcs5a_codiff3 φ η hpos hc x]
  exact bcs5a_gauge_alg (hpos x) hc _ _ _ Z

end gaugeScale

end Existence
end EinsteinSmallDiameter
