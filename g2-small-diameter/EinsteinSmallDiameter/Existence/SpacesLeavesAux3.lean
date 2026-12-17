import EinsteinSmallDiameter.Existence.SpacesWeighted
import EinsteinSmallDiameter.Existence.PackageFieldsAux
import EinsteinSmallDiameter.Existence.Operators
import EinsteinSmallDiameter.Existence.Data
import EinsteinSmallDiameter.Existence.SpacesLeavesAux

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set Bundle

namespace EinsteinSmallDiameter
namespace Existence
open G2

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- Jet formula. -/
theorem slv_jet (D : G2Datum) {k l : ℕ} (G : Alt 3 → Alt k → Alt l)
    (hG : ContDiffOn ℝ ∞ (fun p : Alt 3 × Alt k => G p.1 p.2) {p | IsPositive p.1})
    (hnat : ∀ w, IsPositive w → ∀ (B : E7 ≃L[ℝ] E7) (β : Alt k),
      G (pullAlt (B : E7 →L[ℝ] E7) w) (pullAlt (B : E7 →L[ℝ] E7) β) =
        pullAlt (B : E7 →L[ℝ] E7) (G w β))
    (Φ : E7 → D.M) (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ) {r : ℝ} (hr : 0 < r)
    (hinv : ∀ p ∈ ball (0 : E7) r, (mfderiv 𝓘₇ 𝓘₇ Φ p).IsInvertible)
    (x : D.M) (hΦ0 : Φ 0 = x) :
    ∃ Λ : Alt k × (E7 →L[ℝ] Alt k) → Alt (l + 1), Continuous Λ ∧
      ∀ β : TauCeti.RoughForm 𝓘₇ D.M ℝ k, TauCeti.IsSmoothForm 𝓘₇ 1 β →
        atPoint (k := l + 1) (TauCeti.mextDeriv
          (ofPt fun y => G (atPoint (k := 3) D.φ y) (atPoint (k := k) β y))) x =
        Λ (chartReading Φ β 0, fderiv ℝ (chartReading Φ β) 0) := by
  subst hΦ0
  have hφ1 : TauCeti.IsSmoothForm 𝓘₇ 1 D.φ := D.smooth.of_le (by simp)
  obtain ⟨B', hB⟩ := hinv 0 (mem_ball_self hr)
  let B : E7 ≃L[ℝ] E7 := B'
  have hread : ∀ p ∈ ball (0 : E7) r, ∃ Bp : E7 ≃L[ℝ] E7,
      (Bp : E7 →L[ℝ] E7) = mfderiv 𝓘₇ 𝓘₇ Φ p := fun p hp => by
    obtain ⟨Bp', hBp⟩ := hinv p hp
    exact ⟨Bp', hBp⟩
  set φt : E7 → Alt 3 := chartReading Φ D.φ with hφt
  have hφtd : ContDiff ℝ 1 φt := contDiff_chartReading Φ hΦ D.φ hφ1
  have hφtpos : ∀ p ∈ ball (0 : E7) r, IsPositive (φt p) := fun p hp => by
    obtain ⟨Bp, hBp⟩ := hread p hp
    have h := isPositive_pullAlt (D.positive (Φ p)) Bp
    have e : φt p = pullAlt (Bp : E7 →L[ℝ] E7) (atPoint (k := 3) D.φ (Φ p)) := by
      show (D.φ (Φ p)).compContinuousLinearMap (mfderiv 𝓘₇ 𝓘₇ Φ p) = _
      rw [← hBp]; rfl
    rw [e]; exact h
  have hS : IsOpen {q : Alt 3 × Alt k | IsPositive q.1} :=
    isOpen_setOf_isPositive.preimage continuous_fst
  have hGd : ContDiffOn ℝ 1 (fun p : Alt 3 × Alt k => G p.1 p.2) {p | IsPositive p.1} :=
    hG.of_le (by simp)
  have hfd : ContinuousOn (fun q : Alt 3 × Alt k => fderiv ℝ (fun p : Alt 3 × Alt k => G p.1 p.2) q)
      {p | IsPositive p.1} := hGd.continuousOn_fderiv_of_isOpen hS le_rfl
  have hp0 : IsPositive (φt 0) := hφtpos 0 (mem_ball_self hr)
  refine ⟨fun J => pullAlt (B.symm : E7 →L[ℝ] E7)
    (ContinuousAlternatingMap.alternatizeUncurryFin
      ((fderiv ℝ (fun p : Alt 3 × Alt k => G p.1 p.2) (φt 0, J.1)).comp
        ((fderiv ℝ φt 0).prod J.2))), ?_, ?_⟩
  · have h1 : Continuous fun J : Alt k × (E7 →L[ℝ] Alt k) =>
        fderiv ℝ (fun p : Alt 3 × Alt k => G p.1 p.2) (φt 0, J.1) :=
      hfd.comp_continuous (continuous_const.prodMk continuous_fst) (fun J => hp0)
    have h2 : Continuous fun J : Alt k × (E7 →L[ℝ] Alt k) => (fderiv ℝ φt 0).prod J.2 := by
      exact (ContinuousLinearMap.prodₗᵢ ℝ (E := E7) (F := Alt 3) (G := Alt k)).continuous.comp
        (continuous_const.prodMk continuous_snd)
    have h3 := h1.clm_comp h2
    exact (ContinuousAlternatingMap.compContinuousLinearMapCLM
      (B.symm : E7 →L[ℝ] E7)).continuous.comp
      ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E7 ℝ).continuous.comp h3)
  · intro β hβ
    have hFs : TauCeti.IsSmoothForm 𝓘₇ 1
        (ofPt fun y => G (atPoint (k := 3) D.φ y) (atPoint (k := k) β y) :
          TauCeti.RoughForm 𝓘₇ D.M ℝ l) :=
      slv_isSmoothForm_natural G hG hnat D.φ hφ1 D.positive β hβ
    set Fβ : TauCeti.RoughForm 𝓘₇ D.M ℝ l :=
      ofPt fun y => G (atPoint (k := 3) D.φ y) (atPoint (k := k) β y) with hFβ
    set βt : E7 → Alt k := chartReading Φ β with hβt
    have s1 : chartReading Φ (TauCeti.mextDeriv Fβ) 0 = extDeriv (chartReading Φ Fβ) 0 :=
      chartReading_mextDeriv Φ (hΦ.of_le (by simp)) Fβ hFs 0
    have s2 : chartReading Φ (TauCeti.mextDeriv Fβ) 0 =
        pullAlt (B : E7 →L[ℝ] E7) (atPoint (k := l + 1) (TauCeti.mextDeriv Fβ) (Φ 0)) := by
      show ((TauCeti.mextDeriv Fβ) (Φ 0)).compContinuousLinearMap (mfderiv 𝓘₇ 𝓘₇ Φ 0) = _
      rw [← hB]; rfl
    have s3 : atPoint (k := l + 1) (TauCeti.mextDeriv Fβ) (Φ 0) =
        pullAlt (B.symm : E7 →L[ℝ] E7) (extDeriv (chartReading Φ Fβ) 0) := by
      rw [← s1, s2, pullAlt_symm_pullAlt]
    rw [s3]
    have hβd : ContDiff ℝ 1 βt := contDiff_chartReading Φ hΦ β hβ
    have heq : chartReading Φ Fβ =ᶠ[𝓝 0] fun p => G (φt p) (βt p) := by
      filter_upwards [ball_mem_nhds (0 : E7) hr] with p hp
      obtain ⟨Bp, hBp⟩ := hread p hp
      show (G (D.φ (Φ p)) (β (Φ p))).compContinuousLinearMap (mfderiv 𝓘₇ 𝓘₇ Φ p) =
        G ((D.φ (Φ p)).compContinuousLinearMap (mfderiv 𝓘₇ 𝓘₇ Φ p))
          ((β (Φ p)).compContinuousLinearMap (mfderiv 𝓘₇ 𝓘₇ Φ p))
      rw [← hBp]
      exact (hnat _ (D.positive (Φ p)) Bp _).symm
    have hdG : DifferentiableAt ℝ (fun p : Alt 3 × Alt k => G p.1 p.2) (φt 0, βt 0) :=
      (hGd.contDiffAt (hS.mem_nhds hp0)).differentiableAt one_ne_zero
    have hpair : DifferentiableAt ℝ (fun p : E7 => (φt p, βt p)) 0 :=
      (hφtd.differentiable one_ne_zero 0).prodMk (hβd.differentiable one_ne_zero 0)
    have hder : fderiv ℝ (chartReading Φ Fβ) 0 =
        (fderiv ℝ (fun p : Alt 3 × Alt k => G p.1 p.2) (φt 0, βt 0)).comp
          ((fderiv ℝ φt 0).prod (fderiv ℝ βt 0)) := by
      rw [heq.fderiv_eq]
      have := fderiv_comp (𝕜 := ℝ) (0 : E7) hdG hpair
      rw [DifferentiableAt.fderiv_prodMk (hφtd.differentiable one_ne_zero 0) (hβd.differentiable one_ne_zero 0)] at this
      exact this
    unfold extDeriv
    rw [hder]

end Existence
end EinsteinSmallDiameter
