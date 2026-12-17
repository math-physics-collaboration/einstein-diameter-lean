import EinsteinSmallDiameter.Approx.ShellBoundsLeavesCoreAux4
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesLocAux4

/-!
# Helpers 5: pointwise closeness, positivity and smallness of the error

`sblkx_pointwise_u` is the pointwise bound with the extra hypotheses (`0 ≤ K`, `0 ≤ e`, `hi ≤ 2r_c`).
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

/-- **The pointwise bound with the extra hypotheses `0 ≤ K`, `0 ≤ e`, `hi ≤ 2r_c`.** -/
theorem sblkx_pointwise_u {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ (A₀ C₀ N₀ : ℝ), 0 ≤ C₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ {K : ℝ → ℝ} {lo hi : ℝ} {k : ℕ}
      (om : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover (Is N).P (Is N).AH) ℝ k) {j : ℕ} {e : ℝ},
      (∀ A, 0 ≤ K A) → 0 ≤ e → hi ≤ 2 * Scales.rc (Is N).P →
      TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ om → CoreChartSmall (Is N) K lo hi om j e →
      ∀ q : CoreCover (Is N).P (Is N).AH, lo < (Is N).P.gs * (Is N).AH.r q.1.2 →
        (Is N).P.gs * (Is N).AH.r q.1.2 < hi →
        formNorm (atPoint (phiProd (Is N).P (Is N).AH) q) (atPoint om q) ≤ C₀ * (K A₀ * e) := by
  exact sblo_pointwise' hI hY

/-- `g_s r_Y ≥ 0` and `g_s r_Y < 2r_c` on the core cover. -/
theorem sblkx_gsr_nonneg (I : ConstructionInput) (q : CoreCover I.P I.AH) : 0 ≤ I.P.gs * I.AH.r q.1.2 :=
  mul_nonneg I.P.gs_pos.le (I.AH.r_nonneg _)

theorem sblkx_gsr_lt (I : ConstructionInput) (q : CoreCover I.P I.AH) : I.P.gs * I.AH.r q.1.2 < 2 * Scales.rc I.P := by
  have h1 : I.P.gs * I.AH.r q.1.2 < I.P.r1 := q.2
  have h2 := I.P.r1_le
  unfold Scales.rc; linarith

/-- Lowering the lower end of the region from `0` to `−1` changes nothing (`g_s r_Y ≥ 0`). -/
theorem sblkx_ccs_lo_shift {I : ConstructionInput} {K : ℝ → ℝ} {hi : ℝ} {k : ℕ}
    {om : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ k} {j : ℕ} {e : ℝ}
    (h : CoreChartSmall I K 0 hi om j e) : CoreChartSmall I K (-1) hi om j e := by
  intro Φ s A hs hΦ hr hA1 hA2 hP
  refine h Φ s A hs hΦ (fun p hp ↦ ⟨sblkx_gsr_nonneg I (Φ p), (hr p hp).2⟩) hA1 hA2 hP

/-- The error `Cε log(1/ε)` tends to `0` along the family. -/
theorem sblkx_err_small {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (C X δ : ℝ) (hδ : 0 < δ) :
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ N →
      X * (C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) ≤ δ := by
  obtain ⟨N₁, h⟩ := BulkTorsion.bt_eps_formula hI
  have hε : Tendsto (fun N : ℕ ↦ Scales.ε (Is N).P) atTop (nhds 0) := by
    have hlim : Tendsto (fun N : ℕ ↦ 3 / (2 * Real.pi * ((N + N₁ : ℕ) : ℝ))) atTop (nhds 0) := by
      refine Tendsto.div_atTop tendsto_const_nhds ?_
      refine Tendsto.const_mul_atTop (by positivity) ?_
      exact tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun k : ℕ ↦ (by omega : k ≤ k + N₁)) tendsto_id)
    exact hlim.congr fun N ↦ ((h N).2).symm
  have ht := ShellBoundsDiamAux2.st_xlog_tendsto (X * C) hε
  obtain ⟨N', hN'⟩ := eventually_atTop.1 ((tendsto_order.1 ht).2 δ hδ)
  refine ⟨N', fun N hN ↦ ?_⟩
  have := hN' N (by exact_mod_cast hN)
  have e : X * (C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) =
      X * C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) := by ring
  rw [e]; exact this.le

/-- **Pointwise closeness** `|phiC − φ_prod|_{φ_prod} ≤ X·err` (from `close3` and `sblo_pointwise`). -/
theorem sblkx_close_pw {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (hY : ∀ N, (Is N).AH = (Is 0).AH) (K : ℝ → ℝ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ (X N₀ : ℝ), 0 ≤ X ∧ ∀ N : ℕ, N₀ ≤ N → ∀ S : ShellData (Is N) K,
      S.err = C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) → ShellLow S → ∀ (F : Fam)
      (q : CoreCover (Is N).P (Is N).AH),
      formNorm (atPoint (phiProd (Is N).P (Is N).AH) q)
          (atPoint (phiC S F) q - atPoint (phiProd (Is N).P (Is N).AH) q) ≤ X * S.err := by
  obtain ⟨Kc, Nc, hKc, hc3⟩ := sblkx_close3 hI hF hY K C hC
  obtain ⟨A₀, C₀, Np, hC₀, hpw⟩ := sblkx_pointwise_u hI hY
  refine ⟨C₀ * Kc A₀, max Nc Np, mul_nonneg hC₀ (hKc A₀), fun N hN S hS hL F q ↦ ?_⟩
  have hN1 : Nc ≤ N := (le_max_left _ _).trans hN
  have hN2 : Np ≤ N := (le_max_right _ _).trans hN
  have herr : 0 ≤ S.err := by
    rw [hS, mul_assoc]; exact mul_nonneg (by linarith) (fam_epsLog_nonneg hI N)
  have hsm : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞
      (fun q ↦ (atPoint (phiC S F) q - atPoint (phiProd (Is N).P (Is N).AH) q : Alt 3)) := by
    have := (sblkx_smooth hI N S F).1.add (phiProd_smooth (Is N).P (Is N).AH).neg
    have e : (fun q ↦ (atPoint (phiC S F) q - atPoint (phiProd (Is N).P (Is N).AH) q : Alt 3)) =
        phiC S F + -phiProd (Is N).P (Is N).AH := funext fun q ↦ sub_eq_add_neg _ _
    rw [e]; exact this
  have h := hpw N hN2 (K := Kc) (lo := -1) (hi := 2 * Scales.rc (Is N).P) (k := 3)
    (fun q ↦ (atPoint (phiC S F) q - atPoint (phiProd (Is N).P (Is N).AH) q : Alt 3)) hKc herr le_rfl hsm
    (sblkx_ccs_lo_shift (hc3 N hN1 S hS hL F)) q
    (by linarith [sblkx_gsr_nonneg (Is N) q]) (sblkx_gsr_lt (Is N) q)
  calc _ ≤ C₀ * (Kc A₀ * S.err) := h
    _ = C₀ * Kc A₀ * S.err := by ring

/-- **Positivity of `phiC` and comparison of the norms** once `X·err ≤ δ₀`. -/
theorem sblkx_pos_pw {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (hY : ∀ N, (Is N).AH = (Is 0).AH) (K : ℝ → ℝ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ (X N₀ : ℝ), 0 ≤ X ∧ ∀ N : ℕ, N₀ ≤ N → ∀ S : ShellData (Is N) K,
      S.err = C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) → ShellLow S → ∀ (F : Fam)
      (q : CoreCover (Is N).P (Is N).AH),
      formNorm (atPoint (phiProd (Is N).P (Is N).AH) q)
          (atPoint (phiC S F) q - atPoint (phiProd (Is N).P (Is N).AH) q) ≤ X * S.err ∧
      IsPositive (atPoint (phiC S F) q) ∧
      (∀ ζ : Alt 4, formNorm (atPoint (phiC S F) q) ζ ≤ 2 * formNorm (atPoint (phiProd (Is N).P (Is N).AH) q) ζ) := by
  obtain ⟨X, Nx, hX, hpt⟩ := sblkx_close_pw hI hF hY K C hC
  obtain ⟨δ₀, hδ₀, hpc⟩ := sblo_pos_close
  obtain ⟨Ne, hNe⟩ := sblkx_err_small hI C X δ₀ hδ₀
  refine ⟨X, max Nx Ne, hX, fun N hN S hS hL F q ↦ ?_⟩
  have h1 := hpt N ((le_max_left _ _).trans hN) S hS hL F q
  have h2 := hNe N ((le_max_right _ _).trans hN)
  rw [← hS] at h2
  have hw := apa_phiProd_pos (Is N).P (Is N).AH q
  obtain ⟨hp, -, h4⟩ := hpc (atPoint (phiProd (Is N).P (Is N).AH) q)
    (atPoint (phiC S F) q - atPoint (phiProd (Is N).P (Is N).AH) q) hw (h1.trans h2)
  have e : atPoint (phiProd (Is N).P (Is N).AH) q + (atPoint (phiC S F) q - atPoint (phiProd (Is N).P (Is N).AH) q) =
      atPoint (phiC S F) q := by abel
  rw [e] at hp h4
  exact ⟨h1, hp, h4⟩

end Approx
end EinsteinSmallDiameter
