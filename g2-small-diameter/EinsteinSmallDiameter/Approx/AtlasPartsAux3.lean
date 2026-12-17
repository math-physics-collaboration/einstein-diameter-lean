import EinsteinSmallDiameter.Approx.CoreThetaAux
import EinsteinSmallDiameter.Approx.AtlasPartsAux
import EinsteinSmallDiameter.Approx.AtlasPartsAux2
import EinsteinSmallDiameter.Approx.Verify
import EinsteinSmallDiameter.Existence.ChartSystem
import EinsteinSmallDiameter.Existence.BlowupReadingsAuxC2

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil Existence.AtlasPartsAux

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- Scaling of the frame metric: `‖frame (t³ w) v‖ = t ‖frame w v‖`. -/
theorem apa_frame_smul {w : Alt 3} (hw : IsPositive w) {t : ℝ} (ht : 0 < t) (v : E7) :
    ‖frame (t ^ 3 • w) v‖ = t * ‖frame w v‖ := by
  obtain ⟨A, hA⟩ := hw
  subst hA
  let B : E7 ≃L[ℝ] E7 := (ContinuousLinearEquiv.smulLeft (Units.mk0 t ht.ne')).trans A
  have h1 : (B : E7 →L[ℝ] E7) = (A : E7 →L[ℝ] E7).comp (t • ContinuousLinearMap.id ℝ E7) := by
    ext v; simp [B]
  have h2 : t ^ 3 • pullAlt (A : E7 →L[ℝ] E7) stdPhi = pullAlt (B : E7 →L[ℝ] E7) stdPhi := by
    rw [h1, pullAlt_comp, csAux_pullAlt_smul, pullAlt_id]
  rw [h2, norm_frame_apply_eq B v, norm_frame_apply_eq A v]
  simp [B, norm_smul, abs_of_pos ht]

/-- A positive form is not zero. -/
theorem apa_pos_ne_zero {w : Alt 3} (hw : IsPositive w) : w ≠ 0 := by
  obtain ⟨A, rfl⟩ := hw
  intro h
  have h0 : stdPhi = 0 := by
    have := congrArg (pullAlt (((A.symm : E7 ≃L[ℝ] E7)) : E7 →L[ℝ] E7)) h
    rw [← pullAlt_comp] at this
    have e : ((A : E7 →L[ℝ] E7)).comp ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) =
        ContinuousLinearMap.id ℝ E7 := by ext v; simp
    rw [e, pullAlt_id] at this
    rw [this]; ext v; rfl
  have h7 := G2.inner_phi0_phi0
  rw [← stdPhi_eq_phi0, h0] at h7
  simp at h7



/-- Scalar multiples in the Hölder norm. -/
theorem apa_holder_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (α : ℝ≥0)
    (s : Set E7) (f : E7 → F) {c : ℝ} (hc : 0 < c) :
    holderENormOn k α s (c • f) ≤ ENNReal.ofReal c * holderENormOn k α s f := by
  have hit : ∀ j x, iteratedFDeriv ℝ j (c • f) x = c • iteratedFDeriv ℝ j f x := by
    intro j x
    have h := ContinuousLinearEquiv.iteratedFDeriv_comp_left (𝕜 := ℝ) (f := f) (x := x) (i := j)
      (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne') : F ≃L[ℝ] F)
    have e : (c • f) = (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne') : F ≃L[ℝ] F) ∘ f := by
      funext y; rfl
    rw [e, h]
    ext m
    rfl
  have hc' : ‖c‖ₑ = ENNReal.ofReal c := Real.eNorm_of_nonneg hc.le
  unfold holderENormOn
  rw [mul_add, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun j _ => ?_) ?_
  · refine iSup₂_le fun x hx => ?_
    rw [hit, eNorm_smul, hc']
    exact mul_le_mul' le_rfl (le_iSup₂ (f := fun x (_ : x ∈ s) => ‖iteratedFDeriv ℝ j f x‖ₑ) x hx)
  · refine holder_domRestrict_le fun x hx y hy => ?_
    rw [hit, hit, eDist_eq_eNorm_sub, ← smul_sub, eNorm_smul, hc', ← eDist_eq_eNorm_sub, mul_assoc]
    exact mul_le_mul' le_rfl (edist_le_holder_domRestrict (α := α) (s := s) (iteratedFDeriv ℝ k f) hx hy)

section Nat
variable {N : Type} [TopologicalSpace N] [ChartedSpace E7 N] [IsManifold 𝓘₇ ∞ N]

/-- Reading through `f ∘ Φ` is the reading through `Φ` of the pull-back by `f`. -/
theorem apa_reading_comp (X : SevenManifold) (f : N → X.M) (hf : ContMDiff 𝓘₇ 𝓘₇ ∞ f) (Φ : E7 → N)
    (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ) {k : ℕ} (κ : TauCeti.RoughForm 𝓘₇ X.M ℝ k) (p : E7) :
    chartReading (f ∘ Φ) κ p = chartReading Φ (TauCeti.mpullback 𝓘₇ 𝓘₇ f κ) p := by
  have h2 : MDifferentiableAt 𝓘₇ 𝓘₇ f (Φ p) := (hf.mdifferentiable (by simp)) _
  have h3 : MDifferentiableAt 𝓘₇ 𝓘₇ Φ p := (hΦ.mdifferentiable (by simp)) _
  unfold chartReading
  rw [mfderiv_comp p h2 h3]
  ext v
  rfl

/-- Dilation of a chart: `(Φ ∘ (λ·))^*u = λ^k (Φ^*u)(λ·)`. -/
theorem apa_reading_dil {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘₇ ∞ M]
    (Φ : E7 → M) (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ) {k : ℕ} (u : TauCeti.RoughForm 𝓘₇ M ℝ k) (l : ℝ) (p : E7) :
    chartReading (fun p => Φ (l • p)) u p = l ^ k • chartReading Φ u (l • p) := by
  have hd : DifferentiableAt ℝ (fun p : E7 => l • p) p := (differentiableAt_id.const_smul l)
  have := Existence.brc_chartReading_comp Φ hΦ (fun p : E7 => l • p) u p hd
  have e : fderiv ℝ (fun p : E7 => l • p) p = l • ContinuousLinearMap.id ℝ E7 := by
    exact ((hasFDerivAt_id p).const_smul l).fderiv
  rw [e, csAux_pullAlt_smul, pullAlt_id] at this
  exact this

/-- Positivity of a reading through a chart with invertible differential. -/
theorem apa_reading_pos {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] (Φ : E7 → M)
    (om : TauCeti.RoughForm 𝓘₇ M ℝ 3) (p : E7) (hinv : (mfderiv 𝓘₇ 𝓘₇ Φ p).IsInvertible)
    (hom : IsPositive (om (Φ p))) : IsPositive (chartReading Φ om p) := by
  obtain ⟨B0, hB⟩ := hinv
  let B : E7 ≃L[ℝ] E7 := B0
  have h1 : chartReading Φ om p = pullAlt (B : E7 →L[ℝ] E7) (om (Φ p)) := by
    unfold chartReading pullAlt
    rw [← hB]; rfl
  rw [h1]
  exact csAux_isPositive_pullAlt hom B

/-- Naturality of `T₁` under a local diffeomorphism. -/
theorem apa_T1_pull (D : G2Datum) (f : N → D.M) (hf : ContMDiff 𝓘₇ 𝓘₇ ∞ f)
    (hld : IsLocalDiffeomorph 𝓘₇ 𝓘₇ ∞ f) (q : N) :
    atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ f D.T₁) q =
      atPoint (k := 4) (TauCeti.mextDeriv (TauCeti.mpullback 𝓘₇ 𝓘₇ f D.φ)) q -
        D.τ₀ • Theta (atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ f D.φ) q) := by
  obtain ⟨B0, hB⟩ := hld.isInvertible_mfderiv (by simp) q
  let B : E7 ≃L[ℝ] E7 := B0
  have hψ : atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ f D.φ) q =
      pullAlt (B : E7 →L[ℝ] E7) (atPoint (k := 3) D.φ (f q)) := by
    ext v
    show D.φ (f q) (fun i => mfderiv 𝓘₇ 𝓘₇ f q (v i)) = _
    rw [← hB]; rfl
  have hd : TauCeti.mpullback 𝓘₇ 𝓘₇ f (TauCeti.mextDeriv D.φ) q =
      TauCeti.mextDeriv (TauCeti.mpullback 𝓘₇ 𝓘₇ f D.φ) q :=
    TauCeti.mpullback_mextDeriv_at (hf.of_le (by simp) q)
      ((TauCeti.isSmoothForm_def 1 D.φ).mp (D.smooth.of_le (by simp)) (f q))
  rw [hψ, Theta_pullAlt (w := atPoint (k := 3) D.φ (f q)) (D.positive (f q)) B]
  ext v
  have e1 : (atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ f D.T₁) q) v =
      (TauCeti.mpullback 𝓘₇ 𝓘₇ f (TauCeti.mextDeriv D.φ) q) v -
        D.τ₀ * (Theta (atPoint (k := 3) D.φ (f q))) (fun i => mfderiv 𝓘₇ 𝓘₇ f q (v i)) := by
    show D.T₁ (f q) (fun i => mfderiv 𝓘₇ 𝓘₇ f q (v i)) = _
    rfl
  rw [e1, hd]
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [← hB]
  rfl

end Nat


/-- If `a ∘ b = c` with `a, c` invertible then `b` is invertible. -/
theorem apa_inv_of_comp {a b c : E7 →L[ℝ] E7} (h : a.comp b = c) (ha : a.IsInvertible)
    (hc : c.IsInvertible) : b.IsInvertible := by
  obtain ⟨ea, rfl⟩ := ha
  obtain ⟨ec, rfl⟩ := hc
  refine ⟨ec.trans ea.symm, ContinuousLinearMap.ext fun v => ?_⟩
  have := congrArg (fun L : E7 →L[ℝ] E7 => ea.symm (L v)) h
  simpa using this.symm


theorem apa_enorm_le_holder (k : ℕ) (α : ℝ≥0) {s : Set E7} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : E7 → F) {x : E7} (hx : x ∈ s) : ‖f x‖ₑ ≤ holderENormOn k α s f := by
  unfold holderENormOn
  refine le_trans ?_ le_self_add
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => ⨆ y ∈ s, ‖iteratedFDeriv ℝ j f y‖ₑ)
    (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.succ_pos k)))
  rw [← enorm_iteratedFDeriv_zero' f x]
  exact le_iSup₂ (f := fun y (_ : y ∈ s) => ‖iteratedFDeriv ℝ 0 f y‖ₑ) x hx

theorem apa_phiProd_pos (P : Params) (AH : AtiyahHitchinData) (q : CoreCover P AH) :
    IsPositive (phiProd P AH q) := by
  have h := CoreThetaAux.cta_phiProd_eq P (Construction.AHEndFacts.coreYOfEnd AH) q
  have hp := csAux_isPositive_pullAlt
    (phiN_positive (Construction.AHEndFacts.coreYOfEnd AH) q.1)
    (CoreThetaAux.ctaM P (Construction.AHEndFacts.coreYOfEnd AH) q)
  rw [← h] at hp
  exact hp

end Approx
end EinsteinSmallDiameter
