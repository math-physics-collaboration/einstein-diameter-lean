import EinsteinSmallDiameter.Approx.ReducedFarKb
import EinsteinSmallDiameter.Approx.BulkTorsion
import EinsteinSmallDiameter.Approx.BulkTorsionReduce

/-!
# `kd_far`: transfer of the norm of `dκ_a` from `M` to the bulk cover

`rfe_formNorm_pull`: `|B^*η|_{B^*ω} = |η|_ω`; `rfe_pt`: at `x = bulkMap p` with `r_min(π p) > 4R` and `≥ 2r_c`,
`|dκ_a|_{φ_app}(x) = |d k_a|_{φ_add}(p)`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter

namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil BulkTorsion

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- `|B^*η|_{B^*ω} = |η|_ω` for a positive `ω = A^*φ₀`. -/
theorem rfe_formNorm_pull (A B : E7 ≃L[ℝ] E7) {k : ℕ} (η : Alt k) :
    formNorm (pullAlt (B : E7 →L[ℝ] E7) (pullAlt (A : E7 →L[ℝ] E7) stdPhi)) (pullAlt (B : E7 →L[ℝ] E7) η) =
      formNorm (pullAlt (A : E7 →L[ℝ] E7) stdPhi) η := by
  have h1 : pullAlt (B : E7 →L[ℝ] E7) (pullAlt (A : E7 →L[ℝ] E7) stdPhi) =
      pullAlt ((B.trans A : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) stdPhi := by
    rw [← pullAlt_comp]; rfl
  rw [h1, formNorm_eq, formNorm_eq, ← pullAlt_comp]
  congr 2
  ext v; simp

/-- **Pointwise transfer** `|dκ_a|_{φ_app}(bulkMap p) = |dk_a|_{φ_add}(p)` where the cut-off is `≡ 1` near `p`. -/
theorem rfe_pt (I : ConstructionInput) {K : ℝ → ℝ} (S : ApproxSolution I (l4Inputs I) K)
    (κf : TauCeti.RoughForm 𝓘₇ I.sevenManifold.M ℝ 3) (hsm : TauCeti.IsSmoothForm 𝓘₇ ∞ κf)
    (a : Fin 7) (hR : 0 < I.P.R)
    (hκ : ∀ q : BulkCover I.D, atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) κf) q =
      (1 - cutoff (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D q) / (2 * I.P.R))) • kForm I a q)
    (p : BulkCover I.D) (hfar : 2 * Scales.rc I.P ≤ rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p))
    (hcut : 4 * I.P.R < rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p)) :
    formNorm (atPoint S.φ (bulkMap I p)) (atPoint (k := 4) (TauCeti.mextDeriv κf) (bulkMap I p)) =
      formNorm (atPoint (phiAdd I) p) (atPoint (k := 4) (TauCeti.mextDeriv
        (fun q : BulkCover I.D => kForm I a q : TauCeti.RoughForm 𝓘₇ (BulkCover I.D) ℝ 3)) p) := by
  have hdl := bulkMap_localDiffeo I p
  let B : E7 ≃L[ℝ] E7 := hdl.mfderivToContinuousLinearEquiv (by simp)
  have hbm : MDifferentiableAt 𝓘₇ 𝓘₇ (bulkMap I) p := (bulkMap_smooth I).mdifferentiableAt (by simp)
  -- the open set where the cut-off is trivial
  have hU : IsOpen {q : BulkCover I.D | 4 * I.P.R < rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D q)} :=
    isOpen_lt continuous_const
      ((continuous_rmin I.P.L2_pos I.P.L3_pos I.P.LT_pos).comp (bt_bulkProj_smooth I.D).continuous)
  have hev : ∀ᶠ y in nhds p, TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) κf y =
      (fun q : BulkCover I.D => kForm I a q : TauCeti.RoughForm 𝓘₇ (BulkCover I.D) ℝ 3) y := by
    filter_upwards [hU.mem_nhds hcut] with y hy
    have h1 : (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) κf y : Alt 3) =
        (1 - cutoff (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D y) / (2 * I.P.R))) • kForm I a y := hκ y
    have h2 : 1 - cutoff (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D y) / (2 * I.P.R)) = 1 := by
      unfold cutoff
      have : 1 ≤ rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D y) / (2 * I.P.R) - 1 := by
        rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
        have : 4 * I.P.R < rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D y) := hy
        linarith
      rw [Real.smoothTransition.one_of_one_le this]; ring
    rw [h2, one_smul] at h1
    exact h1
  have hnat := TauCeti.mpullback_mextDeriv_at (I := 𝓘₇) (I' := 𝓘₇)
    ((bulkMap_smooth I).contMDiffAt.of_le (by simp) : ContMDiffAt 𝓘₇ 𝓘₇ 2 (bulkMap I) p)
    (((TauCeti.isSmoothForm_def ∞ κf).mp hsm (bulkMap I p)).of_le (by simp))
  have hd : (atPoint (TauCeti.mextDeriv (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) κf)) p : Alt 4) =
      atPoint (TauCeti.mextDeriv
        (fun q : BulkCover I.D => kForm I a q : TauCeti.RoughForm 𝓘₇ (BulkCover I.D) ℝ 3)) p := by
    show TauCeti.mextDeriv _ p = TauCeti.mextDeriv _ p
    exact TauCeti.mextDeriv_congr_of_eventuallyEq hev
  have h1 : pullAlt (B : E7 →L[ℝ] E7) (atPoint (k := 4) (TauCeti.mextDeriv κf) (bulkMap I p)) =
      atPoint (k := 4) (TauCeti.mextDeriv
        (fun q : BulkCover I.D => kForm I a q : TauCeti.RoughForm 𝓘₇ (BulkCover I.D) ℝ 3)) p := by
    rw [← hd]
    ext v
    have := congrArg (fun A => A v) hnat
    exact this
  have hpb : atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) S.φ) p =
      pullAlt (B : E7 →L[ℝ] E7) (atPoint S.φ (bulkMap I p)) := by
    ext v
    have := TauCeti.mpullback_apply (I := 𝓘₇) (I' := 𝓘₇) (bulkMap I) S.φ p v
    refine this.trans ?_
    rfl
  have he : atPoint (phiAdd I) p = pullAlt (B : E7 →L[ℝ] E7) (atPoint S.φ (bulkMap I p)) := by
    rw [← hpb]; exact (S.bulk_eq p hfar).symm
  obtain ⟨A', hA'⟩ := S.positive (bulkMap I p)
  have hA2 : atPoint S.φ (bulkMap I p) = pullAlt (A' : E7 →L[ℝ] E7) stdPhi := hA'
  rw [← h1, he, hA2]
  exact (rfe_formNorm_pull A' B _).symm

end Approx
end EinsteinSmallDiameter
