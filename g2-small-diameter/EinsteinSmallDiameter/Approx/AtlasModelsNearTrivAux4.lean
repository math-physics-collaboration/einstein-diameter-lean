import EinsteinSmallDiameter.Approx.AtlasModelsNearTrivAux3

/-!
# Trivial model: readings under dilation and a `C^{1,α}` bound from `C²` bounds (T3).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

theorem ntv_pull_smul {k : ℕ} (c : ℝ) (X : E7 →L[ℝ] E7) (om : Alt k) :
    pullAlt (c • X) om = c ^ k • pullAlt X om := by
  ext v
  simp only [pullAlt_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  have h := ContinuousMultilinearMap.map_smul_univ om.toContinuousMultilinearMap (fun _ : Fin k => c)
    (fun i => X (v i))
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- Reading of a dilated raw chart. -/
theorem ntv_reading {D : G2Datum} {c₀ A₀ : ℝ} {x : D.M} {Φ raw : E7 → D.M} (h : RawChart D c₀ A₀ x Φ raw)
    (hc : 0 < c₀) (lam : ℝ) (p : E7) (hp : ‖lam • p‖ < c₀) :
    chartReading (fun q => Φ (lam • q)) D.φ p = lam ^ 3 • chartReading raw D.φ (lam • p) := by
  have hev : (fun q => Φ (lam • q)) =ᶠ[nhds p] raw ∘ (fun q : E7 => lam • q) := by
    have hopen : IsOpen {q : E7 | ‖lam • q‖ < c₀} :=
      isOpen_lt (continuous_norm.comp (continuous_const_smul lam)) continuous_const
    filter_upwards [hopen.mem_nhds hp] with q hq
    show Φ (lam • q) = raw (lam • q)
    rw [h.eq, acpt_sqBall_eq hc (le_of_lt hq)]
  have hmem : lam • p ∈ ball (0 : E7) (2 * c₀) := by
    rw [mem_ball, dist_zero_right]; linarith
  have hrawd : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) raw (lam • p) :=
    (h.smooth.mdifferentiableOn (by simp)).mdifferentiableAt (isOpen_ball.mem_nhds hmem)
  have hτ : DifferentiableAt ℝ (fun q : E7 => lam • q) p := (differentiableAt_id.const_smul lam)
  have hch := chartReading_chain D.φ p hev hrawd hτ
  have hf : fderiv ℝ (fun q : E7 => lam • q) p = lam • ContinuousLinearMap.id ℝ E7 := by
    exact HasFDerivAt.fderiv (show HasFDerivAt (fun q : E7 => lam • q) (lam • ContinuousLinearMap.id ℝ E7) p from (hasFDerivAt_id p).const_smul lam)
  have hid : ∀ om : Alt 3, pullAlt (ContinuousLinearMap.id ℝ E7) om = om := fun om => by ext v; simp [pullAlt_apply]
  rw [hch, hf, ntv_pull_smul, hid]

/-- `holderENormOn` depends only on the germ of the function along the set. -/
theorem ntv_holder_congr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (α : ℝ≥0) (S U : Set E7)
    (hU : IsOpen U) (hSU : S ⊆ U) (f f' : E7 → F) (hff : ∀ q ∈ U, f q = f' q) :
    holderENormOn k α S f = holderENormOn k α S f' := by
  have hev : ∀ x ∈ S, f =ᶠ[nhds x] f' := fun x hx => by
    filter_upwards [hU.mem_nhds (hSU hx)] with q hq using hff q hq
  have hit : ∀ x ∈ S, ∀ j, iteratedFDeriv ℝ j f x = iteratedFDeriv ℝ j f' x :=
    fun x hx j => ((hev x hx).iteratedFDeriv ℝ j).self_of_nhds
  unfold holderENormOn
  congr 1
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    exact iSup_congr (fun x => iSup_congr (fun hx => by rw [hit x hx j]))
  · have : S.domRestrict (iteratedFDeriv ℝ k f) = S.domRestrict (iteratedFDeriv ℝ k f') := by
      funext x; exact hit x x.2 k
    rw [this]

theorem ntv_real_ineq {d α : ℝ} (hd0 : 0 ≤ d) (hd2 : d ≤ 2) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : d ≤ 2 * d ^ α := by
  rcases hd0.eq_or_lt with h | h
  · subst h; simpa using Real.rpow_nonneg (le_refl (0:ℝ)) α
  by_cases h1 : d ≤ 1
  · have : d ^ (1 : ℝ) ≤ d ^ α := Real.rpow_le_rpow_of_exponent_ge h h1 hα1
    rw [Real.rpow_one] at this
    nlinarith [Real.rpow_nonneg hd0 α]
  · have : 1 ≤ d ^ α := Real.one_le_rpow (by linarith) hα0
    linarith

/-- `C^{1,α}` norm on a convex open set of diameter `≤ 2` from `C^0, C^1, C^2` bounds. -/
theorem ntv_HB {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (α : ℝ≥0) (hα : α ≤ 1) (T : Set E7)
    (hTo : IsOpen T) (hTc : Convex ℝ T) (hTd : ∀ a ∈ T, ∀ b ∈ T, dist a b ≤ 2) (h : E7 → F)
    (hf : ContDiffOn ℝ 2 h T) (M0 M1 M2 : ℝ) (hM2 : 0 ≤ M2)
    (b0 : ∀ q ∈ T, ‖h q‖ ≤ M0) (b1 : ∀ q ∈ T, ‖iteratedFDeriv ℝ 1 h q‖ ≤ M1)
    (b2 : ∀ q ∈ T, ‖iteratedFDeriv ℝ 2 h q‖ ≤ M2) :
    holderENormOn 1 α T h ≤ ENNReal.ofReal (M0 + M1 + 2 * M2) := by
  unfold holderENormOn
  have hM0 : 0 ≤ M0 ∨ T = ∅ := by
    rcases T.eq_empty_or_nonempty with h | ⟨q, hq⟩
    · exact Or.inr h
    · exact Or.inl ((norm_nonneg _).trans (b0 q hq))
  have hM1 : 0 ≤ M1 ∨ T = ∅ := by
    rcases T.eq_empty_or_nonempty with h | ⟨q, hq⟩
    · exact Or.inr h
    · exact Or.inl ((norm_nonneg _).trans (b1 q hq))
  rcases T.eq_empty_or_nonempty with hT0 | hTn
  · subst hT0
    simp
  have hM0' : 0 ≤ M0 := hM0.resolve_right hTn.ne_empty
  have hM1' : 0 ≤ M1 := hM1.resolve_right hTn.ne_empty
  have e0 : (⨆ x ∈ T, ‖iteratedFDeriv ℝ 0 h x‖ₑ) ≤ ENNReal.ofReal M0 := by
    refine iSup₂_le (fun x hx => ?_)
    rw [← ofReal_norm, norm_iteratedFDeriv_zero]
    exact ENNReal.ofReal_le_ofReal (b0 x hx)
  have e1 : (⨆ x ∈ T, ‖iteratedFDeriv ℝ 1 h x‖ₑ) ≤ ENNReal.ofReal M1 := by
    refine iSup₂_le (fun x hx => ?_)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (b1 x hx)
  have e2 : eHolderNorm α (T.domRestrict (iteratedFDeriv ℝ 1 h)) ≤ ENNReal.ofReal (2 * M2) := by
    have hw : HolderWith (2 * M2).toNNReal α (T.domRestrict (iteratedFDeriv ℝ 1 h)) := by
      intro a b
      have hdiff : ∀ x ∈ T, DifferentiableAt ℝ (iteratedFDeriv ℝ 1 h) x := fun x hx =>
        (hf.contDiffAt (hTo.mem_nhds hx)).differentiableAt_iteratedFDeriv (by norm_cast)
      have hbd : ∀ x ∈ T, ‖fderiv ℝ (iteratedFDeriv ℝ 1 h) x‖ ≤ M2 := fun x hx => by
        rw [norm_fderiv_iteratedFDeriv]; exact b2 x hx
      have hmv := hTc.norm_image_sub_le_of_norm_fderiv_le hdiff hbd a.2 b.2
      have hdist : dist (T.domRestrict (iteratedFDeriv ℝ 1 h) a) (T.domRestrict (iteratedFDeriv ℝ 1 h) b) ≤
          M2 * dist (a : E7) (b : E7) := by
        rw [dist_eq_norm, dist_eq_norm, ← norm_neg]
        simpa [Set.domRestrict, norm_sub_rev] using hmv
      have hab := hTd a a.2 b b.2
      have hri := ntv_real_ineq dist_nonneg hab (NNReal.coe_nonneg α) (by exact_mod_cast hα)
      have hreal : dist (T.domRestrict (iteratedFDeriv ℝ 1 h) a) (T.domRestrict (iteratedFDeriv ℝ 1 h) b) ≤
          2 * M2 * dist (a : E7) (b : E7) ^ (α : ℝ) := by nlinarith
      rw [edist_dist, edist_dist]
      have : edist (a : E7) (b : E7) = ENNReal.ofReal (dist (a : E7) (b : E7)) := edist_dist _ _
      have hsub : dist (a : Subtype (· ∈ T)) b = dist (a : E7) (b : E7) := rfl
      rw [hsub]
      calc ENNReal.ofReal _ ≤ ENNReal.ofReal (2 * M2 * dist (a : E7) (b : E7) ^ (α : ℝ)) :=
            ENNReal.ofReal_le_ofReal hreal
        _ = ((2 * M2).toNNReal : ℝ≥0∞) * ENNReal.ofReal (dist (a : E7) (b : E7)) ^ (α : ℝ) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg α)]
            rfl
    refine hw.eHolderNorm_le.trans ?_
    rw [ENNReal.ofReal]
  calc _ ≤ (ENNReal.ofReal M0 + ENNReal.ofReal M1) + ENNReal.ofReal (2 * M2) := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        exact add_le_add (add_le_add e0 e1) e2
    _ = _ := by
        rw [← ENNReal.ofReal_add hM0' hM1', ← ENNReal.ofReal_add (by linarith) (by linarith)]

end Approx
end EinsteinSmallDiameter
