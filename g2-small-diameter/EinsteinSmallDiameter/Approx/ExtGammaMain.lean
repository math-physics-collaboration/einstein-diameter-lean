import EinsteinSmallDiameter.Approx.ExtGammaLeaves

/-!
# `extGamma_refReading` from the lemmas of `ExtGammaLeaves.lean`

Assembly: the gauge `Ah` (`exists_gaugeExt`), `φ_ext = phiExtNX Ah`, `Γ` = descent of `Γ_W = χ·(γ_A + m̃g_s⁴β_Ψ + Kφ_ext)`
(`exists_descent`); for a shell centre `q` the reference chart is the unwrapped end chart (`refChart'_endU`; the shell is far
out in the end, `fam_shell_far`); `RefPhi` from `phiProdX_refPhi`; the three `RefOmLoc` from the `W`-bounds
`gammaCore_readU`, `dGammaCore_readU`, `DW_readU` through the bridge `bridge_read` (`refOmLoc_of_pullsTo`), the cut being `1`
on the chart (`gh_ball`, `endCut_one`).
-/

open scoped ContDiff Manifold ENNReal
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel Models
open EndDefs

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- The shell region `{r_c/2 ≤ g_s r_Y}` of the core cover (where `ω = ν^*φ_add` is known). -/
def shellSet (I : ConstructionInput) : Set (CoreCover I.P I.AH) :=
  {q | Scales.rc I.P / 2 ≤ I.P.gs * I.AH.r q.1.2}

theorem pullsTo_mono (P : Params) (AH : AtiyahHitchinData) {k : ℕ}
    {Γ : TauCeti.RoughForm 𝓘₇ (CoreCover P AH) ℝ k} {ΓW : EndRough k} {lo lo' : ℝ} (h : lo ≤ lo')
    (hP : PullsTo P AH Γ ΓW lo) : PullsTo P AH Γ ΓW lo' :=
  fun w hw h1 h2 ↦ hP w hw h1 (h.trans h2)

/-- **From a `W`-reading bound to `RefOmLoc`** (from the bridge `bridge_read`). -/
theorem refOmLoc_of_pullsTo (I : ConstructionInput) {k : ℕ}
    (Γ : TauCeti.RoughForm 𝓘₇ (CoreCover I.P I.AH) ℝ k) (ΓW : EndRough k) (lo : ℝ)
    (hP : PullsTo I.P I.AH Γ ΓW lo) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (hG : GHPt I.P I.AH north x₀ s hi) (S : Set (CoreCover I.P I.AH))
    (hS : ∀ q ∈ S, lo ≤ I.P.gs * I.AH.r q.1.2) (e : ℝ) (j : ℕ)
    (hR : EndReadU I.P n₀ north x₀ ψ₀ s ΓW j e) :
    RefOmLoc (coreCoverOpens I.P I.AH) S Γ (endChartU I.P I.AH n₀ north x₀ ψ₀ s) s e j := by
  refine ⟨ghReadW I.P n₀ north x₀ ψ₀ s ΓW, hR.1, hR.2, fun y hy h hSy ↦ ?_⟩
  unfold ghReadW
  rw [bridge_read I.P I.AH Γ ΓW lo hP n₀ north x₀ ψ₀ s hi hG y hy h (hS _ hSy)]

/-- On the unit ball of a shell chart the cut-off is `1` in a neighbourhood (`gh_ball`: `g_s|z|² ≥ 7r_c/16 > r_c/4`). -/
theorem eg_cut_nhds (I : ConstructionInput) (φe : NX → NX [⋀^Fin 3]→L[ℝ] ℝ) (n₀ : E3) (north : Bool) (x₀ : E3)
    (ψ₀ s : ℝ) (hG : ShellGH I north x₀ s) (v : E7) (hv : v ∈ ball (0 : E7) 1) :
    endGammaW I.P φe =ᶠ[nhds (ghChartW I.P n₀ north x₀ ψ₀ s v)] endGammaCore I.P φe := by
  have hb := (gh_ball I.P I.AH north x₀ ψ₀ s _ hG.1 v hv).1
  have hrc : 0 < Scales.rc I.P := by unfold Scales.rc; exact div_pos I.P.LT_pos (by norm_num)
  have hgs := I.P.gs_pos
  have hlt : Scales.rc I.P / 4 < I.P.gs * sqNorm (ghChartW I.P n₀ north x₀ ψ₀ s v).2 := by
    show Scales.rc I.P / 4 < I.P.gs * sqNorm (ghF I.P north x₀ ψ₀ s (wProj v))
    nlinarith [hG.2, mul_le_mul_of_nonneg_left hb hgs.le]
  have hO : IsOpen {w : W | Scales.rc I.P / 4 < I.P.gs * sqNorm w.2} :=
    isOpen_lt continuous_const (continuous_const.mul (AHEndAux.sqNorm_cont.comp continuous_snd))
  filter_upwards [hO.mem_nhds hlt] with w hw
  show endCut I.P w.2 • endGammaCore I.P φe w = endGammaCore I.P φe w
  rw [endCut_one I.P w.2 hw.le, one_smul]

theorem eg_epsLog_nonneg {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (N : ℕ) :
    0 ≤ Scales.ε (Is N).P ∧ 0 ≤ Real.log (1 / Scales.ε (Is N).P) := by
  set P := (Is N).P with hP
  have hLT := P.LT_pos
  have hL2 := P.L2_ge
  have heq := hI.L2_eq_L3 N
  have hgs := hI.gs_eq N
  have h0 : 0 < Scales.ε P := div_pos P.gs_pos hLT
  have hpi := Real.pi_gt_three
  have hε : Scales.ε P ≤ 1 := by
    unfold Scales.ε
    rw [div_le_one hLT, hgs]
    unfold Scales.mt
    rw [← heq]
    have hL2p : 0 < P.L2 := by linarith
    rw [show 5 * (P.LT / (2 * P.L2 * P.L2)) * P.LT ^ 2 / Real.pi = 5 * P.LT ^ 3 / (2 * P.L2 ^ 2 * Real.pi) by
      field_simp]
    rw [div_le_iff₀ (by positivity)]
    have h16 : P.LT ^ 2 ≤ P.L2 ^ 2 / 16 := by nlinarith
    have h3 : 0 < P.LT * Real.pi := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h16 h3.le, mul_pos (pow_pos hLT 3) (sub_pos.2 hpi)]
  refine ⟨h0.le, Real.log_nonneg ?_⟩
  rw [le_div_iff₀ h0]; linarith

/-- **`extGamma_refReading`, from the lemmas** (same statement as `ExtGammaReduce.extGamma_refReading`). -/
theorem extGamma_refReading_main {Is : ℕ → ConstructionInput} (hI : FamilyScales Is)
    (hF : ∀ N, HasPaperCurvature (Is N)) (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ (C N₀ A₀ : ℝ), 0 ≤ C ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ WT : Fin 3 → TauCeti.RoughForm 𝓘(ℝ, E4) (Is N).AH.Y ℝ 2, IsTNTriple (Is N).AH WT →
      ∀ (F : Fam) (om : TauCeti.RoughForm 𝓘₇ (CoreCover (Is N).P (Is N).AH) ℝ 3),
      LiftsPhiAdd (Is N) F (Scales.rc (Is N).P / 2) om →
      ∃ Γ : TauCeti.RoughForm 𝓘₇ (CoreCover (Is N).P (Is N).AH) ℝ 2,
        TauCeti.IsSmoothForm 𝓘₇ ∞ Γ ∧
        (∀ (g : coreGroup) (q : CoreCover (Is N).P (Is N).AH),
          atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇
            (fun q' : CoreCover (Is N).P (Is N).AH ↦ g • q') Γ) q = atPoint Γ q) ∧
        ∀ (q : CoreCover (Is N).P (Is N).AH) (s : ℝ), 0 < s →
          Scales.rc (Is N).P / 2 ≤ (Is N).P.gs * (Is N).AH.r q.1.2 →
          (Is N).P.gs * (Is N).AH.r q.1.2 ≤ 2 * Scales.rc (Is N).P →
          s ≤ max (Is N).P.gs ((Is N).P.gs * (Is N).AH.r q.1.2) →
          RefPhi (phiProdX (Is N).P (Is N).AH) (refChart' (Is N).P (Is N).AH q.1 s) s A₀ ∧
          RefOmLoc (coreCoverOpens (Is N).P (Is N).AH) (shellSet (Is N)) Γ
            (refChart' (Is N).P (Is N).AH q.1 s) s
            (Scales.rc (Is N).P * (C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P))) 3 ∧
          RefOmLoc (coreCoverOpens (Is N).P (Is N).AH) (shellSet (Is N))
            (fun q ↦ atPoint (k := 3) (TauCeti.mextDeriv Γ) q) (refChart' (Is N).P (Is N).AH q.1 s) s
            (C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) 3 ∧
          RefOmLoc (coreCoverOpens (Is N).P (Is N).AH) (shellSet (Is N))
            (fun q ↦ (atPoint om q - atPoint (phiCoreTN (Is N) WT F) q -
              atPoint (k := 3) (TauCeti.mextDeriv Γ) q : Alt 3)) (refChart' (Is N).P (Is N).AH q.1 s) s
            (|Scales.τ₀ (Is N).P| * Scales.rc (Is N).P *
              (C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P))) 3 := by
  obtain ⟨Cg, Ng, -, hG⟩ := exists_gaugeExt hI hF
  obtain ⟨NS, hS⟩ := split_identity hI hF
  obtain ⟨NE1, hE1⟩ := phiExt_smooth hI hF Cg
  obtain ⟨NE5, hE5⟩ := phiExt_inv hI hF Cg
  obtain ⟨C1, N1, hC1, hA1⟩ := gammaCore_readU hI hF hY Cg
  obtain ⟨C2, N2, hC2, hA2⟩ := dGammaCore_readU hI hF hY Cg
  obtain ⟨C3, N3, hC3, hA3⟩ := DW_readU hI hF hY Cg
  obtain ⟨Nf, hf⟩ := fam_shell_far hI hY
  obtain ⟨A₀, -, hφ⟩ := phiProdX_refPhi hI hY
  set N₀ : ℕ := max Ng (max NS (max NE1 (max NE5 (max N1 (max N2 (max N3 Nf)))))) with hN₀
  refine ⟨max C1 (max C2 C3), (N₀ : ℝ), A₀, hC1.trans (le_max_left _ _), fun N hN WT hWT F om hom ↦ ?_⟩
  have hN' : N₀ ≤ N := by exact_mod_cast hN
  have hNg : Ng ≤ N := le_trans (by omega) hN'
  have hNS : NS ≤ N := le_trans (by omega) hN'
  have hNE1 : NE1 ≤ N := le_trans (by omega) hN'
  have hNE5 : NE5 ≤ N := le_trans (by omega) hN'
  have hN1 : N1 ≤ N := le_trans (by omega) hN'
  have hN2 : N2 ≤ N := le_trans (by omega) hN'
  have hN3 : N3 ≤ N := le_trans (by omega) hN'
  have hNf : Nf ≤ N := le_trans (by omega) hN'
  obtain ⟨Ah, hAh⟩ := hG N hNg F
  set φe := phiExtNX (Is N).P F Ah with hφe
  have hφs := hE1 N hNE1 F Ah hAh
  obtain ⟨hσ, hcore⟩ := hE5 N hNE5 F Ah hAh
  obtain ⟨hfar1, -⟩ := hf N hNf
  have hgs := (Is N).P.gs_pos
  have hR1 := (Is N).AH.two_lt_R₁
  have hrc : 0 < Scales.rc (Is N).P := by unfold Scales.rc; exact div_pos (Is N).P.LT_pos (by norm_num)
  have hr1 : (Is N).P.r1 = 2 * Scales.rc (Is N).P := by rw [hI.r1_eq N]; unfold Scales.rc; ring
  obtain ⟨hε, hlog⟩ := eg_epsLog_nonneg hI N
  have hfar32 : 32 * (Is N).P.gs < Scales.rc (Is N).P := by nlinarith
  obtain ⟨Γ, hΓs, hΓi, hΓP, hdΓP⟩ := x3_exists_descent' (Is N) (by nlinarith) hr1 (endGammaW (Is N).P φe)
    (endGammaW_smooth' (Is N).P (hI.r1_eq N) hfar32 φe hφs) (fun w hw ↦ endGammaW_zero (Is N).P φe w hw)
    (endGammaW_Q8' (Is N).P (hI.r1_eq N) φe hφs.continuousOn hσ)
    (endGammaW_core' (Is N).P (hI.r1_eq N) φe hφs.continuousOn hcore)
  refine ⟨Γ, hΓs, hΓi, fun q s hs hlo hhi hsle ↦ ?_⟩
  have hR2 : 2 * (Is N).AH.R₁ < (Is N).AH.r q.1.2 := by
    have : (Is N).P.gs * (2 * (Is N).AH.R₁) < (Is N).P.gs * (Is N).AH.r q.1.2 := by nlinarith
    exact lt_of_mul_lt_mul_left this hgs.le
  obtain ⟨nb, x₀, ψ₀, hz, hGH, hx, -⟩ := refChart'_endU (Is N).P (Is N).AH q.1 hs hR2 hsle hhi
  have hSG : ShellGH (Is N) nb x₀ s := ⟨hGH, by rw [hx]; exact hlo⟩
  have hShell : ∀ q' ∈ shellSet (Is N), Scales.rc (Is N).P / 2 ≤ (Is N).P.gs * (Is N).AH.r q'.1.2 := fun q' hq' ↦ hq'
  have hdW : ∀ v ∈ ball (0 : E7) 1, extDeriv (endGammaW (Is N).P φe) (ghChartW (Is N).P q.1.1 nb x₀ ψ₀ s v) =
      extDeriv (endGammaCore (Is N).P φe) (ghChartW (Is N).P q.1.1 nb x₀ ψ₀ s v) := fun v hv ↦
    extDeriv_congr_nhds _ _ _ (eg_cut_nhds (Is N) φe q.1.1 nb x₀ ψ₀ s hSG v hv)
  refine ⟨hφ N q.1 s ⟨hs, hhi, hsle⟩, ?_, ?_, ?_⟩
  · rw [hz]
    refine refOmLoc_of_pullsTo (Is N) Γ (endGammaW (Is N).P φe) 0 hΓP q.1.1 nb x₀ ψ₀ s _ hGH (shellSet (Is N))
      (fun q' hq' ↦ (div_nonneg hrc.le (by norm_num)).trans hq') _ 3 ?_
    refine endReadU_congr (Is N).P q.1.1 nb x₀ ψ₀ s (endGammaCore (Is N).P φe) _ 3 _
      (fun v hv ↦ ((eg_cut_nhds (Is N) φe q.1.1 nb x₀ ψ₀ s hSG v hv).eq_of_nhds).symm) ?_
    refine ⟨(hA1 N hN1 F Ah hAh q.1.1 nb x₀ ψ₀ s hSG).1, (hA1 N hN1 F Ah hAh q.1.1 nb x₀ ψ₀ s hSG).2.trans
      (ENNReal.ofReal_le_ofReal ?_)⟩
    gcongr
    exact le_max_left _ _
  · rw [hz]
    refine refOmLoc_of_pullsTo (Is N) _ (fun w ↦ extDeriv (endGammaW (Is N).P φe) w) 0 hdΓP q.1.1 nb x₀ ψ₀ s _ hGH
      (shellSet (Is N)) (fun q' hq' ↦ (div_nonneg hrc.le (by norm_num)).trans hq') _ 3 ?_
    refine endReadU_congr (Is N).P q.1.1 nb x₀ ψ₀ s (k := 3) (fun w ↦ extDeriv (endGammaCore (Is N).P φe) w) _ 3 _
      (fun v hv ↦ (hdW v hv).symm) ?_
    refine ⟨(hA2 N hN2 F Ah hAh q.1.1 nb x₀ ψ₀ s hSG).1, (hA2 N hN2 F Ah hAh q.1.1 nb x₀ ψ₀ s hSG).2.trans
      (ENNReal.ofReal_le_ofReal ?_)⟩
    gcongr
    exact (le_max_left _ _).trans (le_max_right _ _)
  · rw [hz]
    have hTN := pullsTo_mono (Is N).P (Is N).AH (show 3 * (Is N).P.gs * (Is N).AH.R₁ ≤ Scales.rc (Is N).P / 2 by nlinarith)
      (phiCoreTN_pullsTo (Is N) WT hWT F)
    have hDP := pullsTo_D (Is N) om (phiCoreTN (Is N) WT F) Γ _ _ _ (Scales.rc (Is N).P / 2)
      (hS N hNS F Cg Ah hAh om hom) hTN (pullsTo_mono (Is N).P (Is N).AH (div_nonneg hrc.le (by norm_num)) hdΓP)
    refine refOmLoc_of_pullsTo (Is N) _ _ (Scales.rc (Is N).P / 2) hDP q.1.1 nb x₀ ψ₀ s _ hGH (shellSet (Is N)) hShell _ 3 ?_
    refine endReadU_congr (Is N).P q.1.1 nb x₀ ψ₀ s (k := 3) _ _ 3 _ (fun v hv ↦ ?_)
      ⟨(hA3 N hN3 F Ah hAh q.1.1 nb x₀ ψ₀ s hSG).1, (hA3 N hN3 F Ah hAh q.1.1 nb x₀ ψ₀ s hSG).2.trans
        (ENNReal.ofReal_le_ofReal ?_)⟩
    · simp only [hdW v hv]
      rfl
    · have hτ : 0 ≤ |Scales.τ₀ (Is N).P| * Scales.rc (Is N).P := mul_nonneg (abs_nonneg _) hrc.le
      gcongr
      exact (le_max_right _ _).trans (le_max_right _ _)

end Approx
end EinsteinSmallDiameter
