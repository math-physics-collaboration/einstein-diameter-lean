import EinsteinSmallDiameter.Existence.BlowupKernelAux

/-!
# Helpers 2 for `BlowupKernel.lean` (flat kernel, uniform convergence)

Invertibility of `dΦ` from positivity of the rescaled reading, naturality of `inner3φ` under the
rescaled readings, and continuity of `inner3φ` near `(φ₀, c, k)`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set MeasureTheory

namespace EinsteinSmallDiameter
namespace Existence

theorem bk_iota_std (v : E7) (h : (stdPhi : Alt 3).curryLeft v = 0) : v = 0 := by
  rw [stdPhi_eq_phi0] at h
  have h1 := G2.inner_wedge_iota_phi0 v (G2.flat v)
  rw [h] at h1
  have h2 : TauCeti.alternatingFormInner E7 1 (G2.flat v) (G2.flat v) = 0 := by
    have hz : G2.wedgeN (show 1 + 2 = 3 from rfl) (G2.flat v) (0 : E7 [⋀^Fin 2]→L[ℝ] ℝ) = 0 := by
      ext w; rw [G2.wedgeN_apply]; simp
    rw [hz, map_zero, LinearMap.zero_apply] at h1
    linarith
  have h3 := TauCeti.alternatingFormInner_self_eq_zero.1 h2
  have h4 := congrArg (fun f : E7 [⋀^Fin 1]→L[ℝ] ℝ => f ![v]) h3
  simpa [G2.flat] using h4


/-- If `a = c • B^*w` is positive then `B` is invertible. -/
theorem bk_equiv_of_pos (B : E7 →L[ℝ] E7) (w : Alt 3) (c : ℝ)
    (h : IsPositive (c • pullAlt B w)) : ∃ S : E7 ≃L[ℝ] E7, (S : E7 →L[ℝ] E7) = B := by
  obtain ⟨A, hA⟩ := h
  have hinj : Function.Injective B := by
    refine (injective_iff_map_eq_zero B).2 fun u hu' => ?_
    have h0 : (c • pullAlt B w).curryLeft u = 0 := by
      ext v
      simp [pullAlt, hu']
    rw [hA] at h0
    have h1 : (stdPhi : Alt 3).curryLeft (A u) = 0 := by
      ext v
      have h5 := DFunLike.congr_fun h0 (fun i => A.symm (v i))
      rw [ContinuousAlternatingMap.curryLeft_apply_apply, pullAlt_apply] at h5
      rw [ContinuousAlternatingMap.curryLeft_apply_apply]
      have h6 : (fun j => (A : E7 →L[ℝ] E7) ((Matrix.vecCons u (fun i => A.symm (v i)) : Fin 3 → E7) j)) =
          (Matrix.vecCons (A u) v : Fin 3 → E7) := by
        funext j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp
        · simp
      rw [h6] at h5
      simpa using h5
    have := bk_iota_std _ h1
    exact A.map_eq_zero_iff.1 this
  have hsurj : Function.Surjective B :=
    (LinearMap.injective_iff_surjective (f := (B : E7 →ₗ[ℝ] E7))).1 hinj
  exact ⟨ContinuousLinearEquiv.ofBijective B (LinearMap.ker_eq_bot.2 hinj)
    (LinearMap.range_eq_top.2 hsurj), by ext v; simp⟩


theorem bk_pullAlt_smul {k : ℕ} (c : ℝ) (B : E7 →L[ℝ] E7) (w : Alt k) :
    pullAlt (c • B) w = c ^ k • pullAlt B w := by
  ext v
  simp only [pullAlt_apply, ContinuousAlternatingMap.smul_apply]
  have := w.toMultilinearMap.map_smul_univ (fun _ => c) (fun i => B (v i))
  simpa [smul_eq_mul, Finset.prod_const] using this

theorem bk_key_eq {w : Alt 3} (hw : IsPositive w) (S0 : E7 ≃L[ℝ] E7) (r t : ℝ) (hr : r ≠ 0)
    (η κ : Alt 3) :
    inner3φ ((r⁻¹) ^ 3 • pullAlt (S0 : E7 →L[ℝ] E7) w)
      ((t * (r⁻¹) ^ 3) • pullAlt (S0 : E7 →L[ℝ] E7) η)
      ((r⁻¹) ^ 3 • pullAlt (S0 : E7 →L[ℝ] E7) κ) = t * inner3φ w η κ := by
  have hc : r⁻¹ ≠ 0 := inv_ne_zero hr
  let S : E7 ≃L[ℝ] E7 := (ContinuousLinearEquiv.smulLeft (Units.mk0 r⁻¹ hc)).trans S0
  have hS : (S : E7 →L[ℝ] E7) =
      (S0 : E7 →L[ℝ] E7).comp (r⁻¹ • ContinuousLinearMap.id ℝ E7) := by
    ext v; simp [S]
  have hp : ∀ x : Alt 3, pullAlt (S : E7 →L[ℝ] E7) x = (r⁻¹) ^ 3 • pullAlt (S0 : E7 →L[ℝ] E7) x := by
    intro x
    rw [hS, pullAlt_comp, bk_pullAlt_smul, pullAlt_id]
  have h1 := csn_inner3φ_pullAlt hw S η κ
  rw [hp, hp, hp] at h1
  rw [mul_smul, csn_inner3φ_smul_left, h1]


theorem bk_norm_le_holder {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (j : ℕ) (α : ℝ≥0)
    (s : Set E7) (f : E7 → F) {p : E7} (hp : p ∈ s) {e : ℝ}
    (h : holderENormOn j α s f ≤ ENNReal.ofReal e) : ‖f p‖ ≤ max e 0 := by
  have h2 : ENNReal.ofReal ‖f p‖ ≤ holderENormOn j α s f := by
    unfold holderENormOn
    refine le_trans ?_ le_self_add
    refine le_trans ?_ (Finset.single_le_sum (f := fun i =>
      ⨆ x ∈ s, ‖iteratedFDeriv ℝ i f x‖ₑ) (fun _ _ => zero_le)
      (Finset.mem_range.2 (Nat.succ_pos j)))
    refine le_trans ?_ (le_iSup₂ (f := fun q (_ : q ∈ s) => ‖iteratedFDeriv ℝ 0 f q‖ₑ) p hp)
    rw [← ofReal_norm, norm_iteratedFDeriv_zero]
  have h3 := h2.trans h
  rcases (ENNReal.ofReal_le_ofReal_iff' ).1 h3 with h4 | h4
  · exact h4.trans (le_max_left _ _)
  · exact h4.trans (le_max_right _ _)

theorem bk_isPositive_stdPhi : IsPositive stdPhi :=
  ⟨ContinuousLinearEquiv.refl ℝ E7, by simp⟩

theorem bk_cont_inner (c k : Alt 3) {ε : ℝ} (hε : 0 < ε) : ∃ d > 0, ∀ W a b : Alt 3,
    ‖W - stdPhi‖ < d → ‖a - c‖ < d → ‖b - k‖ < d →
      IsPositive W ∧ |inner3φ W a b - inner3φ stdPhi c k| < ε := by
  have hmem : {p : Alt 3 × Alt 3 × Alt 3 | IsPositive p.1} ∈ 𝓝 (stdPhi, c, k) :=
    (isOpen_setOf_isPositive.preimage continuous_fst).mem_nhds bk_isPositive_stdPhi
  have hca : ContinuousAt (fun p : Alt 3 × Alt 3 × Alt 3 => inner3φ p.1 p.2.1 p.2.2) (stdPhi, c, k) :=
    bk_continuousOn_inner3.continuousAt hmem
  obtain ⟨d1, hd1, hd1'⟩ := Metric.continuousAt_iff.1 hca ε hε
  obtain ⟨d2, hd2, hd2'⟩ := Metric.isOpen_iff.1 isOpen_setOf_isPositive stdPhi bk_isPositive_stdPhi
  refine ⟨min d1 d2, lt_min hd1 hd2, fun W a b hW ha hb => ⟨?_, ?_⟩⟩
  · exact hd2' (by rw [Metric.mem_ball, dist_eq_norm]; exact hW.trans_le (min_le_right _ _))
  · have := hd1' (x := (W, a, b)) (by
      rw [Prod.dist_eq, Prod.dist_eq, dist_eq_norm, dist_eq_norm, dist_eq_norm]
      simp only [max_lt_iff]
      exact ⟨hW.trans_le (min_le_left _ _), ha.trans_le (min_le_left _ _),
        hb.trans_le (min_le_left _ _)⟩)
    simpa [Real.dist_eq] using this


/-- Pointwise comparison: if the three rescaled readings at `p` are close to `(φ₀, c, k)` then
`w(x)⁻¹⟨η, κ⟩_{φ(Φ p)}` is close to `⟨c, k⟩_{φ₀}` (naturality under the invertible `d Φ_p`). -/
theorem bk_pointwise_conv (D : G2Datum) (δ : ℝ) (x : D.M) (Φ : E7 → D.M) (p : E7)
    (η κ : TauCeti.RoughForm 𝓘(ℝ, E7) D.M ℝ 3) (c k : Alt 3) {ε d : ℝ}
    (hd : ∀ W a b : Alt 3, ‖W - stdPhi‖ < d → ‖a - c‖ < d → ‖b - k‖ < d →
      IsPositive W ∧ |inner3φ W a b - inner3φ stdPhi c k| < ε)
    (h1 : ‖(D.ρ x)⁻¹ ^ 3 • chartReading Φ D.φ p - stdPhi‖ < d)
    (h2 : ‖rescRead D δ x Φ η p - c‖ < d)
    (h3 : ‖(D.ρ x)⁻¹ ^ 3 • chartReading Φ κ p - k‖ < d) :
    |(D.w δ x)⁻¹ * inner3φ (D.φ (Φ p)) (η (Φ p)) (κ (Φ p)) - inner3φ stdPhi c k| < ε := by
  have hpos := (hd _ _ _ h1 h2 h3).1
  have hr : D.ρ x ≠ 0 := (csAux_rho_pos D x).ne'
  let B : E7 →L[ℝ] E7 := mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) Φ p
  have hB : ∀ u : TauCeti.RoughForm 𝓘(ℝ, E7) D.M ℝ 3, chartReading Φ u p = pullAlt B (u (Φ p)) :=
    fun u => rfl
  rw [hB] at hpos h1 h3
  obtain ⟨S0, hS0⟩ := bk_equiv_of_pos B (D.φ (Φ p)) ((D.ρ x)⁻¹ ^ 3) hpos
  have h2' : rescRead D δ x Φ η p = (((D.w δ x)⁻¹ * (D.ρ x)⁻¹ ^ 3)) • pullAlt B (η (Φ p)) := rfl
  rw [h2'] at h2
  rw [← hS0] at h1 h2 h3
  have hk := (hd _ _ _ h1 h2 h3).2
  have key := bk_key_eq (D.positive (Φ p)) S0 (D.ρ x) (D.w δ x)⁻¹ hr (η (Φ p)) (κ (Φ p))
  have hk' : |(D.w δ x)⁻¹ * inner3φ (D.φ (Φ p)) (η (Φ p)) (κ (Φ p)) - inner3φ stdPhi c k| < ε := by
    convert hk using 3
    exact key.symm
  exact hk'

end Existence
end EinsteinSmallDiameter
