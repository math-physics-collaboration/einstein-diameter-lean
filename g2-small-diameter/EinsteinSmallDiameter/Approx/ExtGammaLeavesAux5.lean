import EinsteinSmallDiameter.Approx.ExtGammaLeavesAux4

open scoped ContDiff Manifold ENNReal
open Filter Metric Set TauCeti

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel Models
open EndDefs
open NPD6

theorem K_integrable_X1 {k : ℕ} (om : NX → NX [⋀^Fin (k + 1)]→L[ℝ] ℝ) (ρ : ℝ)
    (hc : ContinuousOn om (sBall E3 E3 ρ)) (x : NX) (hx : ‖x.2‖ < ρ) :
    IntervalIntegrable (fun t : ℝ => ((om (x.1, t • x.2)).curryLeft (0, x.2)).compContinuousLinearMap (mDil t))
      MeasureTheory.volume 0 1 := by
  have hmaps : ∀ t ∈ Icc (0 : ℝ) 1, (x.1, t • x.2) ∈ sBall E3 E3 ρ := by
    intro t ht
    show ‖t • x.2‖ < ρ
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have h0 : 0 ≤ ‖x.2‖ := norm_nonneg _
    nlinarith [ht.2, ht.1]
  have hω : ContinuousOn (omgK_X1 om) ({x} ×ˢ Icc (0 : ℝ) 1) := by
    have h1 := (ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM (𝕜 := ℝ) (E := NX × ℝ) (F := NX)
        (G := ℝ) (ι := Fin (k + 1))).comp (contDiff_Hlin.continuous : Continuous (Hlin : NX × ℝ → _))
    have h2 : ContinuousOn (fun q : NX × ℝ => om (Hm q)) ({x} ×ˢ Icc (0 : ℝ) 1) := by
      refine hc.comp (contDiff_Hm.continuous.continuousOn) ?_
      rintro ⟨p, t⟩ ⟨hp, ht⟩
      rw [mem_singleton_iff] at hp
      subst hp
      exact hmaps t ht
    exact h1.continuousOn.clm_apply h2
  have := intervalIntegrable_curryLeft_inl_of_continuousOn hω
  have e : (fun t : ℝ => ((omgK_X1 om (x, t)).curryLeft (0, 1)).compContinuousLinearMap
      (ContinuousLinearMap.inl ℝ NX ℝ)) = fun t : ℝ => ((om (x.1, t • x.2)).curryLeft (0, x.2)).compContinuousLinearMap
      (mDil t) := funext fun t => integrand_eq_K_X1 om x t
  rw [e] at this
  exact this

theorem endRadialK_inv'_X1 {k : ℕ} (om : NX → NX [⋀^Fin (k + 1)]→L[ℝ] ℝ) (T : NX → NX) (f : E3 → E3)
    (M : E3 →L[ℝ] E3) (hT : ∀ p, T p = (f p.1, M p.2)) (hM : ∀ X, ‖M X‖ = ‖X‖) (hf : Differentiable ℝ f)
    (ρ : ℝ) (hc : ContinuousOn om {p : NX | ‖p.2‖ < ρ})
    (h : NXInv om T {p : NX | ‖p.2‖ < ρ}) : NXInv (endRadialK om) T {p : NX | ‖p.2‖ < ρ} := by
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
  have hTp : T p = (f p.1, M p.2) := hT p
  -- the integrand relation
  have hrel : ∀ s ∈ Icc (0 : ℝ) 1,
      (((om (f p.1, s • M p.2)).curryLeft (0, M p.2)).compContinuousLinearMap (mDil s)).compContinuousLinearMap D =
        ((om (p.1, s • p.2)).curryLeft (0, p.2)).compContinuousLinearMap (mDil s) := by
    intro s hs
    have hh := h _ (hseg s hs)
    rw [hT, hDT (p.1, s • p.2) rfl] at hh
    simp only at hh
    have hMs : M (s • p.2) = s • M p.2 := map_smul M s p.2
    rw [hMs] at hh
    ext v
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.curryLeft_apply_apply]
    have := congrArg (fun α : NX [⋀^Fin (k + 1)]→L[ℝ] ℝ => α (Fin.cons (0, p.2) (⇑(mDil s) ∘ v))) hh
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply] at this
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
  rw [← hcomm]
  exact intervalIntegral.integral_congr fun s hs => by
    rw [Set.uIcc_of_le zero_le_one] at hs
    exact hrel s hs

end Approx
end EinsteinSmallDiameter
