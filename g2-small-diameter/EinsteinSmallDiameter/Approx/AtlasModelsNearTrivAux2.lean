import EinsteinSmallDiameter.Approx.AtlasModelsNearTrivAux1

/-!
# Trivial model: dilation of `C^{k,α}` norms (used by T3, T8).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

theorem ntv_edist_smul_le (lam : ℝ) (hl0 : 0 < lam) (hl1 : lam ≤ 1) (a b : E7) :
    edist (lam • a) (lam • b) ≤ edist a b := by
  rw [edist_dist, edist_dist]
  apply ENNReal.ofReal_le_ofReal
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hl0]
  nlinarith [dist_nonneg (x := a) (y := b)]

theorem ntv_holder_comp {G1 G2 : Type*} [NormedAddCommGroup G1] [NormedAddCommGroup G2] (α : ℝ≥0)
    (lam : ℝ) (hl0 : 0 < lam) (hl1 : lam ≤ 1) (S T : Set E7) (hS : ∀ x ∈ S, lam • x ∈ T)
    (F1 : E7 → G1) (F2 : E7 → G2) (hle : ∀ x ∈ S, ∀ y ∈ S, dist (F1 x) (F1 y) ≤ dist (F2 (lam • x)) (F2 (lam • y))) :
    eHolderNorm α (S.domRestrict F1) ≤ eHolderNorm α (T.domRestrict F2) := by
  by_cases hH : eHolderNorm α (T.domRestrict F2) = ⊤
  · rw [hH]; exact le_top
  have hmem : MemHolder α (T.domRestrict F2) := eHolderNorm_lt_top.1 (lt_top_iff_ne_top.2 hH)
  have hw := hmem.holderWith
  have hC := hmem.coe_nnHolderNorm_eq_eHolderNorm
  have hw' : HolderWith (nnHolderNorm α (T.domRestrict F2)) α (S.domRestrict F1) := by
    intro a b
    have h1 : edist (S.domRestrict F1 a) (S.domRestrict F1 b) ≤
        edist (T.domRestrict F2 ⟨lam • (a : E7), hS a a.2⟩) (T.domRestrict F2 ⟨lam • (b : E7), hS b b.2⟩) := by
      rw [edist_dist, edist_dist]
      exact ENNReal.ofReal_le_ofReal (hle a a.2 b b.2)
    refine h1.trans ((hw _ _).trans ?_)
    gcongr
    show edist (lam • (a : E7)) (lam • (b : E7)) ≤ edist (a : E7) (b : E7)
    exact ntv_edist_smul_le lam hl0 hl1 _ _
  rw [← hC]
  exact hw'.eHolderNorm_le

theorem ntv_dil {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (α : ℝ≥0) (lam : ℝ) (hl0 : 0 < lam)
    (hl1 : lam ≤ 1) (S T : Set E7) (hT : IsOpen T) (hS : ∀ x ∈ S, lam • x ∈ T) (f : E7 → F)
    (hf : ContDiffOn ℝ k f T) :
    holderENormOn k α S (fun p => f (lam • p)) ≤ holderENormOn k α T f := by
  set g : E7 →L[ℝ] E7 := lam • ContinuousLinearMap.id ℝ E7 with hg
  have hgx : ∀ x, g x = lam • x := fun x => by simp [hg]
  have hgn : ‖g‖ ≤ 1 := by
    have h1 : ‖g‖ ≤ ‖lam‖ * ‖ContinuousLinearMap.id ℝ E7‖ := norm_smul_le lam (ContinuousLinearMap.id ℝ E7)
    have h2 := (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E7))
    rw [Real.norm_eq_abs, abs_of_pos hl0] at h1; nlinarith [norm_nonneg (ContinuousLinearMap.id ℝ E7)]
  have hcomp : (fun p => f (lam • p)) = f ∘ g := by funext p; simp [hgx]
  have hopen : IsOpen (g ⁻¹' T) := hT.preimage g.continuous
  have hD : ∀ x ∈ S, ∀ j ≤ k, iteratedFDeriv ℝ j (f ∘ g) x =
      (iteratedFDeriv ℝ j f (lam • x)).compContinuousLinearMap (fun _ => g) := by
    intro x hx j hj
    have hxT : g x ∈ T := by rw [hgx]; exact hS x hx
    have h1 := g.iteratedFDerivWithin_comp_right hf hT.uniqueDiffOn hopen.uniqueDiffOn hxT (i := j) (by exact_mod_cast hj)
    rw [iteratedFDerivWithin_of_isOpen j hopen (show x ∈ g ⁻¹' T from hxT),
      iteratedFDerivWithin_of_isOpen j hT hxT, hgx] at h1
    exact h1
  have hnorm : ∀ (j : ℕ)
      (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => E7) F),
      ‖M.compContinuousLinearMap (fun _ => g)‖ ≤ ‖M‖ := by
    intro j M
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have : ∏ _i : Fin j, ‖g‖ ≤ 1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; exact pow_le_one₀ (norm_nonneg _) hgn
    nlinarith [norm_nonneg M]
  rw [hcomp]
  unfold holderENormOn
  refine add_le_add ?_ ?_
  · refine Finset.sum_le_sum (fun j hj => ?_)
    have hj' : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    refine iSup₂_le (fun x hx => ?_)
    refine le_trans ?_ (le_iSup₂ (f := fun y (_ : y ∈ T) => ‖iteratedFDeriv ℝ j f y‖ₑ) (lam • x) (hS x hx))
    rw [hD x hx j hj']
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hnorm j (iteratedFDeriv ℝ j f (lam • x)))
  · have hle : ∀ x ∈ S, ∀ y ∈ S, dist (iteratedFDeriv ℝ k (f ∘ g) x) (iteratedFDeriv ℝ k (f ∘ g) y) ≤
        dist (iteratedFDeriv ℝ k f (lam • x)) (iteratedFDeriv ℝ k f (lam • y)) := by
      intro x hx y hy
      rw [hD x hx k le_rfl, hD y hy k le_rfl, dist_eq_norm, dist_eq_norm]
      have : (iteratedFDeriv ℝ k f (lam • x)).compContinuousLinearMap (fun _ => g) -
          (iteratedFDeriv ℝ k f (lam • y)).compContinuousLinearMap (fun _ => g) =
          (iteratedFDeriv ℝ k f (lam • x) - iteratedFDeriv ℝ k f (lam • y)).compContinuousLinearMap (fun _ => g) := by
        ext m; rfl
      rw [this]
      exact hnorm k _
    exact ntv_holder_comp α lam hl0 hl1 S T hS (iteratedFDeriv ℝ k (f ∘ g)) (iteratedFDeriv ℝ k f) hle

end Approx
end EinsteinSmallDiameter
