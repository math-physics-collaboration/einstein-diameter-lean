import EinsteinSmallDiameter.Approx.ShellBoundsLeavesShellGlueAux4

/-!
# `sbla_tube_identity`
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

/-- The algebraic identity on the core cover: `phiC = ω_F − d(shellG) − shellE`. -/
theorem sblsga_core_identity (I : ConstructionInput) {K : ℝ → ℝ} (S : ShellData I K) (F : Fam)
    (q : CoreCover I.P I.AH) :
    atPoint (phiC S F) q = atPoint (omegaOf S F) q -
      atPoint (k := 3) (TauCeti.mextDeriv (shellG S F)) q - atPoint (shellE S F) q := by
  have hχ := sblc_chi_smooth I (sblc_gsR1_lt I)
  have hχΓ : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (fun q' : CoreCover I.P I.AH ↦ shellChi I q' • S.Γ F q') :=
    (S.Γ_smooth F).fun_smul hχ
  have hG : shellG S F = S.Γ F + -(fun q' : CoreCover I.P I.AH ↦ shellChi I q' • S.Γ F q') := by
    funext q'
    exact (fun (c : ℝ) (w : Alt 2) ↦ by module : ∀ (c : ℝ) (w : Alt 2),
      (1 - c) • w = w + -(c • w)) _ _
  have hd : TauCeti.mextDeriv (shellG S F) = TauCeti.mextDeriv (S.Γ F) +
      -TauCeti.mextDeriv (fun q' : CoreCover I.P I.AH ↦ shellChi I q' • S.Γ F q') := by
    rw [hG, TauCeti.IsSmoothForm.mextDeriv_add ((S.Γ_smooth F).of_le (by simp))
      (hχΓ.neg.of_le (by simp)), TauCeti.mextDeriv_neg]
  have hdq := congrFun hd q
  have key : ∀ a b : Alt 3, a + -b = a - b := fun a b ↦ by abel
  have hdq' : atPoint (k := 3) (TauCeti.mextDeriv (shellG S F)) q =
      atPoint (k := 3) (TauCeti.mextDeriv (S.Γ F)) q -
        atPoint (k := 3) (TauCeti.mextDeriv (fun q' : CoreCover I.P I.AH ↦ shellChi I q' • S.Γ F q')) q := by
    show TauCeti.mextDeriv (shellG S F) q = _
    rw [hdq]
    exact key _ _
  rw [hdq']
  have hE : atPoint (shellE S F) q = atPoint (S.D F) q - shellChi I q • atPoint (S.D F) q :=
    (fun (c : ℝ) (w : Alt 3) ↦ by module :
      ∀ (c : ℝ) (w : Alt 3), (1 - c) • w = w - c • w) _ _
  rw [hE]
  have key2 : ∀ (core d1 d2 D : Alt 3) (c : ℝ),
      core + d2 + c • D = (core + d1 + D) - (d1 - d2) - (D - c • D) := fun _ _ _ _ _ ↦ by abel
  exact key2 _ _ _ _ _

theorem sblsga_tube_identity {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (hY : ∀ N, (Is N).AH = (Is 0).AH) (K : ℝ → ℝ) :
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ N → ∀ S : ShellData (Is N) K, ShellLow S →
      ∀ (φM : TauCeti.RoughForm 𝓘(ℝ, E7) (Is N).sevenManifold.M ℝ 3)
        (GM : TauCeti.RoughForm 𝓘(ℝ, E7) (Is N).sevenManifold.M ℝ 2)
        (EM : TauCeti.RoughForm 𝓘(ℝ, E7) (Is N).sevenManifold.M ℝ 3),
      TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ φM → TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ GM →
      TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ EM →
      (∀ p : BulkCover (Is N).D, 3 * Scales.rc (Is N).P / 2 < rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT
          (bulkProj (Is N).D p) →
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) φM) p = atPoint (phiAdd (Is N)) p ∧
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) GM) p = 0 ∧
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) EM) p = 0) →
      (∀ F q, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap (Is N) F) φM) q = atPoint (phiC S F) q ∧
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap (Is N) F) GM) q = atPoint (shellG S F) q ∧
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap (Is N) F) EM) q = atPoint (shellE S F) q) →
      ∀ p : BulkCover (Is N).D,
        Scales.rc (Is N).P ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D p) →
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) φM) p =
          atPoint (phiAdd (Is N)) p -
            atPoint (k := 3) (TauCeti.mextDeriv (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) GM)) p -
            atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) EM) p := by
  refine ⟨0, fun N _ S hL φM GM EM hφs hGs hEs hB hCo p hp1 ↦ ?_⟩
  obtain ⟨hrc, ha, ha1, hr1⟩ := sblsga_scales (Is N) (hI.r1_eq N)
  set α := TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) φM with hα
  set γ := TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) GM with hγ
  set ε := TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) EM with hε
  have hγs : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ γ := sblsga_pull_smooth (bulkMap_smooth (Is N)) hGs
  by_cases hA : 3 * Scales.rc (Is N).P / 2 < rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D p)
  · have hev : ∀ᶠ y in nhds p, γ y = (0 : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover (Is N).D) ℝ 2) y := by
      filter_upwards [(sblsga_bulk_open (Is N) _).mem_nhds hA] with y hy
      exact (hB y hy).2.1
    have hd : atPoint (k := 3) (TauCeti.mextDeriv γ) p = 0 := by
      have h := TauCeti.mextDeriv_congr_of_eventuallyEq hev
      show TauCeti.mextDeriv γ p = 0
      rw [h]
      simp
    rw [(hB p hA).1, hd, (hB p hA).2.2]
    simp
  · push_neg at hA
    obtain ⟨F, q, hRq, hrq, hν⟩ := sblsga_core_point (Is N) p (by linarith)
    obtain ⟨U, hU, hqU, ℓ, hℓ, hlq, hνU, hsp⟩ := hL.split F q p (by rw [hrq]; linarith) hν
    obtain ⟨W, hW, hqW, hWU, hWl, hinv⟩ := sblsga_lift_props (Is N) F q p hU hqU ℓ hℓ hlq hνU hRq
    obtain ⟨B1, hB1⟩ := hinv
    let B0 : E7 ≃L[ℝ] E7 := B1
    have hB0 : (B0 : E7 →L[ℝ] E7) = mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ q := hB1
    have hℓq : ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ ℓ q := (hWl q hqW).1
    have hα' : ∀ y ∈ W, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ α) y = atPoint (phiC S F) y :=
      fun y hy ↦ (sblsga_nat_eq (Is N) F φM ℓ hW hWl y hy).trans (hCo F y).1
    have hγ' : ∀ y ∈ W, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ γ) y = atPoint (shellG S F) y :=
      fun y hy ↦ (sblsga_nat_eq (Is N) F GM ℓ hW hWl y hy).trans (hCo F y).2.1
    have hε' : ∀ y ∈ W, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ ε) y = atPoint (shellE S F) y :=
      fun y hy ↦ (sblsga_nat_eq (Is N) F EM ℓ hW hWl y hy).trans (hCo F y).2.2
    have P1 : pullAlt (B0 : E7 →L[ℝ] E7) (atPoint α p) = atPoint (phiC S F) q := by
      rw [← hα' q hqW, ← hlq]
      exact (sblsga_pull_apply ℓ α q B0 hB0).symm
    have P2 : pullAlt (B0 : E7 →L[ℝ] E7) (atPoint (phiAdd (Is N)) p) = atPoint (omegaOf S F) q := by
      rw [← (hsp q hqU), ← hlq]
      exact (sblsga_pull_apply ℓ (phiAdd (Is N)) q B0 hB0).symm
    have hevγ : ∀ᶠ y in nhds q, TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ γ y = shellG S F y := by
      filter_upwards [hW.mem_nhds hqW] with y hy using hγ' y hy
    have c3 : TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ (TauCeti.mextDeriv γ) q =
        TauCeti.mextDeriv (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ γ) q := by
      refine TauCeti.mpullback_mextDeriv_at (hℓq.of_le (by simp)) ?_
      rw [hlq]
      exact ((TauCeti.isSmoothForm_def 1 γ).mp (hγs.of_le (by simp))) p
    have P3 : pullAlt (B0 : E7 →L[ℝ] E7) (atPoint (k := 3) (TauCeti.mextDeriv γ) p) =
        atPoint (k := 3) (TauCeti.mextDeriv (shellG S F)) q := by
      have h1 := sblsga_pull_apply ℓ (TauCeti.mextDeriv γ) q B0 hB0
      rw [hlq] at h1
      have h2 : TauCeti.mextDeriv (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ γ) q =
          TauCeti.mextDeriv (shellG S F) q := TauCeti.mextDeriv_congr_of_eventuallyEq hevγ
      exact h1.symm.trans (c3.trans h2)
    have P4 : pullAlt (B0 : E7 →L[ℝ] E7) (atPoint ε p) = atPoint (shellE S F) q := by
      rw [← hε' q hqW, ← hlq]
      exact (sblsga_pull_apply ℓ ε q B0 hB0).symm
    apply sblsga_pullAlt_inj B0
    rw [sblsga_pullAlt_sub, sblsga_pullAlt_sub, P1, P2, P3, P4]
    exact sblsga_core_identity (Is N) S F q

end Approx
end EinsteinSmallDiameter
