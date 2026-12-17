import EinsteinSmallDiameter.Approx.ShellBoundsLeavesCoreAux1

/-!
# Helpers 2: `phiC` on `{g_s r_Y ≤ r_c}` and on `{g_s r_Y > 3r_c/2}`
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

theorem sblkx_mfderiv_zero_of_min {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘(ℝ, E7) ∞ M]
    {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, ℝ) ∞ f) {q : M} (hmin : IsLocalMin f q) :
    mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, ℝ) f q = 0 := by
  have hd : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, ℝ) f q := (hf.mdifferentiable (by simp)) q
  have hm := hmin.comp_extChartAt_symm (I := 𝓘(ℝ, E7))
  rw [hd.mfderiv]
  have := hm.fderiv_eq_zero
  have e1 : ⇑(extChartAt 𝓘(ℝ, E7) q) = ⇑(chartAt E7 q) := by ext; simp
  have e2 : ⇑(extChartAt 𝓘(ℝ, E7) q).symm = ⇑(chartAt E7 q).symm := by ext; simp
  rw [e1, e2] at this
  simp [writtenInExtChartAt, this]

/-- `d(χ_cΓ)(q) = 0` at a point with `g_s r_Y ≤ r_c`. -/
theorem sblkx_d_chi_smul_zero (I : ConstructionInput) {K : ℝ → ℝ} (S : ShellData I K) (F : Fam)
    (q : CoreCover I.P I.AH) (hq : I.P.gs * I.AH.r q.1.2 ≤ Scales.rc I.P) :
    atPoint (k := 3) (TauCeti.mextDeriv (fun q' : CoreCover I.P I.AH ↦ shellChi I q' • S.Γ F q')) q = 0 := by
  have hχ := sblkx_chi_smooth I
  have h0 : shellChi I q = 0 := sblkx_chi_zero I hq
  have hmin : IsLocalMin (shellChi I) q := Filter.Eventually.of_forall fun y ↦ by
    rw [h0]; exact sblkx_chi_nonneg I y
  have hmf := sblkx_mfderiv_zero_of_min hχ hmin
  have hdχ : TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, E7) (shellChi I)) q = 0 := 
    TauCeti.mextDeriv_ofFunction_apply_eq_zero_iff.mpr hmf
  have hfd : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, ℝ) (shellChi I) q := (hχ.mdifferentiable (by simp)) q
  have hΓd := ((S.Γ_smooth F).contMDiff.mdifferentiable (by simp)) q
  apply ContinuousAlternatingMap.ext
  intro v
  have := TauCeti.mextDeriv_fun_smul (x := q) hfd hΓd v
  show TauCeti.mextDeriv (fun q' : CoreCover I.P I.AH ↦ shellChi I q' • S.Γ F q') q v = 0
  rw [this, TauCeti.RoughForm.wedge_apply]
  simp [hdχ, h0]

theorem sblkx_core_eq (I : ConstructionInput) {K : ℝ → ℝ} (S : ShellData I K) (F : Fam) (q : CoreCover I.P I.AH)
    (hq : I.P.gs * I.AH.r q.1.2 ≤ Scales.rc I.P) :
    atPoint (phiC S F) q = atPoint (phiProd I.P I.AH) q + Scales.mt I.P • atPoint S.φ₁ q +
      aCore I F q • w12 (lam I.P I.AH 0 q) (w11 (lam I.P I.AH 1 q) (lam I.P I.AH 2 q)) := by
  have h := sblkx_d_chi_smul_zero I S F q hq
  have h0 := sblkx_chi_zero I hq
  show (atPoint (phiCore I S.φ₁ F) q +
    atPoint (k := 3) (TauCeti.mextDeriv (fun q' : CoreCover I.P I.AH ↦ shellChi I q' • S.Γ F q')) q +
    shellChi I q • atPoint (S.D F) q : Alt 3) = _
  rw [h, h0]
  simp only [add_zero, zero_smul]
  rfl

theorem sblkx_eq_omega (I : ConstructionInput) {K : ℝ → ℝ} (S : ShellData I K) (F : Fam) (q : CoreCover I.P I.AH)
    (hq : 3 * Scales.rc I.P / 2 < I.P.gs * I.AH.r q.1.2) :
    atPoint (phiC S F) q = atPoint (omegaOf S F) q ∧ atPoint (shellG S F) q = 0 ∧ atPoint (shellE S F) q = 0 := by
  have h1 := sblkx_chi_one I hq.le
  have hpi : Continuous (fun q : CoreCover I.P I.AH ↦ I.AH.r q.1.2) :=
    I.AH.r_continuous.comp (continuous_snd.comp continuous_subtypeVal)
  have hopen : IsOpen {q' : CoreCover I.P I.AH | 3 * Scales.rc I.P / 2 < I.P.gs * I.AH.r q'.1.2} :=
    isOpen_lt continuous_const (continuous_const.mul hpi)
  have hev : ∀ᶠ y in nhds q, (fun q' : CoreCover I.P I.AH ↦ shellChi I q' • S.Γ F q') y = S.Γ F y := by
    filter_upwards [hopen.mem_nhds hq] with y hy
    show shellChi I y • S.Γ F y = S.Γ F y
    rw [sblkx_chi_one I (le_of_lt hy), one_smul]
  have hd := TauCeti.mextDeriv_congr_of_eventuallyEq hev
  refine ⟨?_, ?_, ?_⟩
  · show (atPoint (phiCore I S.φ₁ F) q +
      atPoint (k := 3) (TauCeti.mextDeriv (fun q' : CoreCover I.P I.AH ↦ shellChi I q' • S.Γ F q')) q +
      shellChi I q • atPoint (S.D F) q : Alt 3) = (atPoint (phiCore I S.φ₁ F) q +
        atPoint (k := 3) (TauCeti.mextDeriv (S.Γ F)) q + atPoint (S.D F) q : Alt 3)
    rw [show atPoint (k := 3) (TauCeti.mextDeriv (fun q' : CoreCover I.P I.AH ↦ shellChi I q' • S.Γ F q')) q =
      atPoint (k := 3) (TauCeti.mextDeriv (S.Γ F)) q from hd, h1, one_smul]
  · show (1 - shellChi I q) • S.Γ F q = 0
    rw [h1]; simp
  · show (1 - shellChi I q) • S.D F q = 0
    rw [h1]; simp

end Approx
end EinsteinSmallDiameter
