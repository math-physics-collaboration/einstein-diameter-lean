import EinsteinSmallDiameter.Approx.ExtGammaLeavesAux5
import EinsteinSmallDiameter.Approx.ExtGammaCoreAux4

/-!
# `exists_gaugeExt`: generic radial-homotopy facts (file 1)

* `endRadialK_equivar_X5`: `K` commutes with `T = (f n, M X)` up to a scalar `c` (`c = 1`: `endRadialK_inv'_X1`; `c = -1`: oddness).
* `iota0_zero_of_odd_X5`: an odd `2`-form (`σ^*G = -G`) restricts to `0` on `{X = 0}`, i.e. `π^*ι₀^*G = 0`.
-/

open scoped ContDiff Manifold ENNReal
open Filter Metric Set TauCeti

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel Models
open EndDefs
open NPD6

theorem endRadialK_equivar_X5 {k : ℕ} (om : NX → NX [⋀^Fin (k + 1)]→L[ℝ] ℝ) (T : NX → NX) (f : E3 → E3)
    (M : E3 →L[ℝ] E3) (hT : ∀ p, T p = (f p.1, M p.2)) (hM : ∀ X, ‖M X‖ = ‖X‖) (hf : Differentiable ℝ f)
    (ρ : ℝ) (hc : ContinuousOn om {p : NX | ‖p.2‖ < ρ}) (c : ℝ)
    (h : ∀ p ∈ {p : NX | ‖p.2‖ < ρ}, (om (T p)).compContinuousLinearMap (fderiv ℝ T p) = c • om p) :
    ∀ p ∈ {p : NX | ‖p.2‖ < ρ},
      (endRadialK om (T p)).compContinuousLinearMap (fderiv ℝ T p) = c • endRadialK om p := by
  intro p hp
  have hp' : ‖p.2‖ < ρ := hp
  set D : NX →L[ℝ] NX := ((fderiv ℝ f p.1).comp (ContinuousLinearMap.fst ℝ E3 E3)).prod
    (M.comp (ContinuousLinearMap.snd ℝ E3 E3)) with hD
  have hDT : ∀ q : NX, q.1 = p.1 → fderiv ℝ T q = D := by
    intro q hq
    have hTf : T = fun q : NX => (f q.1, M q.2) := funext hT
    have h1 : HasFDerivAt (fun q : NX => f q.1) ((fderiv ℝ f p.1).comp (ContinuousLinearMap.fst ℝ E3 E3)) q := by
      have := ((hf q.1).hasFDerivAt).comp q (ContinuousLinearMap.fst ℝ E3 E3).hasFDerivAt
      rw [hq] at this
      exact this
    have h2 : HasFDerivAt (fun q : NX => M q.2) (M.comp (ContinuousLinearMap.snd ℝ E3 E3)) q :=
      M.hasFDerivAt.comp q (ContinuousLinearMap.snd ℝ E3 E3).hasFDerivAt
    rw [hTf]
    exact (h1.prodMk h2).fderiv
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, (p.1, s • p.2) ∈ {p : NX | ‖p.2‖ < ρ} := by
    intro s hs
    show ‖s • p.2‖ < ρ
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    have h0 : 0 ≤ ‖p.2‖ := norm_nonneg _
    nlinarith [hs.2, hs.1]
  have hrel : ∀ s ∈ Icc (0 : ℝ) 1,
      (((om (f p.1, s • M p.2)).curryLeft (0, M p.2)).compContinuousLinearMap (mDil s)).compContinuousLinearMap D =
        c • ((om (p.1, s • p.2)).curryLeft (0, p.2)).compContinuousLinearMap (mDil s) := by
    intro s hs
    have hh := h _ (hseg s hs)
    rw [hT, hDT (p.1, s • p.2) rfl] at hh
    simp only at hh
    have hMs : M (s • p.2) = s • M p.2 := map_smul M s p.2
    rw [hMs] at hh
    ext v
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.curryLeft_apply_apply,
      ContinuousAlternatingMap.smul_apply]
    have := congrArg (fun α : NX [⋀^Fin (k + 1)]→L[ℝ] ℝ => α (Fin.cons (0, p.2) (⇑(mDil s) ∘ v))) hh
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.smul_apply] at this
    have e : ⇑D ∘ Fin.cons (0, p.2) (⇑(mDil s) ∘ v) =
        Matrix.vecCons (0, M p.2) (⇑(mDil s) ∘ ⇑D ∘ v) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [hD]
      · simp [hD, mDil]
    rw [e] at this
    exact this
  have hint : IntervalIntegrable (fun t : ℝ => ((om (f p.1, t • M p.2)).curryLeft (0, M p.2)).compContinuousLinearMap
      (mDil t)) MeasureTheory.volume 0 1 :=
    K_integrable_X1 om ρ hc (f p.1, M p.2) (by show ‖M p.2‖ < ρ; rw [hM]; exact hp')
  rw [hT p, hDT p rfl]
  unfold endRadialK
  simp only
  let L : (NX [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (NX [⋀^Fin k]→L[ℝ] ℝ) :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM D
  have hcomm := L.intervalIntegral_comp_comm hint
  have hL : ∀ α : NX [⋀^Fin k]→L[ℝ] ℝ, L α = α.compContinuousLinearMap D := fun α => rfl
  simp only [hL] at hcomm
  rw [← hcomm, ← intervalIntegral.integral_smul]
  exact intervalIntegral.integral_congr fun s hs => by
    rw [Set.uIcc_of_le zero_le_one] at hs
    exact hrel s hs

/-- An odd `2`-form `G(σp)∘dσ = -G p` (σ = reflection `X ↦ -X`) restricts to `0` on `{X = 0}`: `G(n,0)` vanishes on pairs
of vectors of the form `(u, 0)`. -/
theorem iota0_zero_of_odd_X5 (G : NX → NX [⋀^Fin 2]→L[ℝ] ℝ) (n : E3)
    (h : (G (nxSigma (n, 0))).compContinuousLinearMap (fderiv ℝ nxSigma (n, 0)) = -G (n, 0)) :
    (G (n, 0)).compContinuousLinearMap (mDil 0) = 0 := by
  have hd : fderiv ℝ nxSigma (n, 0) =
      (ContinuousLinearMap.fst ℝ E3 E3).prod (-(ContinuousLinearMap.snd ℝ E3 E3)) := by
    have : nxSigma = fun p : NX => (p.1, -p.2) := rfl
    rw [this]
    exact (((ContinuousLinearMap.fst ℝ E3 E3).hasFDerivAt).prodMk
      ((ContinuousLinearMap.snd ℝ E3 E3).hasFDerivAt.neg)).fderiv
  have hs : nxSigma (n, 0) = (n, 0) := by simp [nxSigma]
  rw [hs, hd] at h
  ext v
  have := congrArg (fun α : NX [⋀^Fin 2]→L[ℝ] ℝ => α (⇑(mDil 0) ∘ v)) h
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.neg_apply] at this
  have e : ⇑((ContinuousLinearMap.fst ℝ E3 E3).prod (-(ContinuousLinearMap.snd ℝ E3 E3))) ∘ (⇑(mDil 0) ∘ v) =
      ⇑(mDil 0) ∘ v := by
    funext i; simp [mDil]; rfl
  rw [e] at this
  change (G (n, 0)) (⇑(mDil 0) ∘ v) = 0
  linarith

end Approx
end EinsteinSmallDiameter
