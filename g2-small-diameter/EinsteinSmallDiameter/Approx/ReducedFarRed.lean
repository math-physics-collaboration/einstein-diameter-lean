import EinsteinSmallDiameter.Approx.ReducedFarStd
import EinsteinSmallDiameter.Approx.ReducedFarE
import EinsteinSmallDiameter.Approx.ReducedFarC
import EinsteinSmallDiameter.Approx.ReducedFarD
import EinsteinSmallDiameter.Approx.ReducedFarF
import EinsteinSmallDiameter.Approx.CFBound

/-!
# `red_far`: transfer to the standard frame

`rfr_kForm`: `k_a = cofr^* k_a^std`; `rfr_facts`: the pull-backs of `dκ_b`, `κ_b`, `φ_app` by `d bulkMap` at a point of the bulk cover;
`rfr_pt`: the pointwise error `|∗_φ P κ_a − τ Σ 𝖬 κ_b|_φ` equals the standard-frame error of `s8c_std_bound`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter

namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil BulkTorsion

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- `k_a = cofr^* k_a^std`. -/
theorem rfr_kForm (I : ConstructionInput) (a : Fin 7) (p : BulkCover I.D) :
    kForm I a p = pullAlt (cofr I p) (s8cK a) := by
  have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by fin_cases a <;> simp
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (bt_pullAlt_cofr_e3' I p 0 1 6).symm
  · exact (bt_pullAlt_cofr_e3' I p 0 2 4).symm
  · exact (bt_pullAlt_cofr_e3' I p 0 3 5).symm
  · exact (bt_pullAlt_cofr_e3' I p 1 2 3).symm
  · exact (bt_pullAlt_cofr_e3' I p 1 4 5).symm
  · exact (bt_pullAlt_cofr_e3' I p 3 4 6).symm
  · exact (bt_pullAlt_cofr_e3' I p 2 5 6).symm

/-- The linear isomorphism `d bulkMap_p`. -/
noncomputable def rfrB (I : ConstructionInput) (p : BulkCover I.D) : E7 ≃L[ℝ] E7 :=
  (bulkMap_localDiffeo I p).mfderivToContinuousLinearEquiv (by simp)

/-- The pull-backs by `d bulkMap` at a bulk point `p` with `r_min(πp) > 4R`, `≥ 2r_c`. -/
theorem rfr_facts (I : ConstructionInput) {K : ℝ → ℝ} (S : ApproxSolution I (l4Inputs I) K)
    (κf : TauCeti.RoughForm 𝓘₇ I.sevenManifold.M ℝ 3) (hsm : TauCeti.IsSmoothForm 𝓘₇ ∞ κf)
    (a : Fin 7) (hR : 0 < I.P.R)
    (hκ : ∀ q : BulkCover I.D, atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) κf) q =
      (1 - cutoff (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D q) / (2 * I.P.R))) • kForm I a q)
    (p : BulkCover I.D) (hfar : 2 * Scales.rc I.P ≤ rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p))
    (hcut : 4 * I.P.R < rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p)) :
      pullAlt ((rfrB I p : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (atPoint (k := 4) (TauCeti.mextDeriv κf) (bulkMap I p)) =
        atPoint (k := 4) (TauCeti.mextDeriv
          (fun q : BulkCover I.D => kForm I a q : TauCeti.RoughForm 𝓘₇ (BulkCover I.D) ℝ 3)) p ∧
      pullAlt ((rfrB I p : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (atPoint (k := 3) κf (bulkMap I p)) = kForm I a p ∧
      atPoint (phiAdd I) p = pullAlt ((rfrB I p : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (atPoint S.φ (bulkMap I p)) := by
  set B : E7 ≃L[ℝ] E7 := rfrB I p with hBd
  have hU : IsOpen {q : BulkCover I.D | 4 * I.P.R < rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D q)} :=
    isOpen_lt continuous_const
      ((continuous_rmin I.P.L2_pos I.P.L3_pos I.P.LT_pos).comp (bt_bulkProj_smooth I.D).continuous)
  have hcut1 : ∀ y : BulkCover I.D, 4 * I.P.R < rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D y) →
      1 - cutoff (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D y) / (2 * I.P.R)) = 1 := by
    intro y hy
    unfold cutoff
    have : 1 ≤ rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D y) / (2 * I.P.R) - 1 := by
      rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
      linarith
    rw [Real.smoothTransition.one_of_one_le this]; ring
  have hev : ∀ᶠ y in nhds p, TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) κf y =
      (fun q : BulkCover I.D => kForm I a q : TauCeti.RoughForm 𝓘₇ (BulkCover I.D) ℝ 3) y := by
    filter_upwards [hU.mem_nhds hcut] with y hy
    have h1 : (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) κf y : Alt 3) =
        (1 - cutoff (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D y) / (2 * I.P.R))) • kForm I a y := hκ y
    rw [hcut1 y hy, one_smul] at h1
    exact h1
  have hnat := TauCeti.mpullback_mextDeriv_at (I := 𝓘₇) (I' := 𝓘₇)
    ((bulkMap_smooth I).contMDiffAt.of_le (by simp) : ContMDiffAt 𝓘₇ 𝓘₇ 2 (bulkMap I) p)
    (((TauCeti.isSmoothForm_def ∞ κf).mp hsm (bulkMap I p)).of_le (by simp))
  have hd : (atPoint (TauCeti.mextDeriv (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) κf)) p : Alt 4) =
      atPoint (TauCeti.mextDeriv
        (fun q : BulkCover I.D => kForm I a q : TauCeti.RoughForm 𝓘₇ (BulkCover I.D) ℝ 3)) p := by
    show TauCeti.mextDeriv _ p = TauCeti.mextDeriv _ p
    exact TauCeti.mextDeriv_congr_of_eventuallyEq hev
  have hpb : ∀ {k : ℕ} (u : TauCeti.RoughForm 𝓘₇ I.sevenManifold.M ℝ k),
      atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) u) p = pullAlt (B : E7 →L[ℝ] E7) (atPoint u (bulkMap I p)) := by
    intro k u
    ext v
    have := TauCeti.mpullback_apply (I := 𝓘₇) (I' := 𝓘₇) (bulkMap I) u p v
    refine this.trans ?_
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [← hd]
    ext v
    have := congrArg (fun A => A v) hnat
    exact this
  · rw [← hpb κf]
    have h1 : (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) κf p : Alt 3) =
        (1 - cutoff (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) / (2 * I.P.R))) • kForm I a p := hκ p
    rw [hcut1 p hcut, one_smul] at h1
    exact h1
  · rw [← hpb S.φ]; exact (S.bulk_eq p hfar).symm

/-- Naturality of the error expression under a linear isomorphism. -/
theorem rfr_pull_err (w : Alt 3) (hw : IsPositive w) (B : E7 ≃L[ℝ] E7) (τ : ℝ)
    (Mr : Matrix (Fin 7) (Fin 7) ℝ) (a : Fin 7) (D : Alt 4) (k : Fin 7 → Alt 3) :
    pullAlt (B : E7 →L[ℝ] E7) (starφ w Models.four_add_three (D - τ • fderiv ℝ Theta w (k a)) -
        τ • ∑ b, Mr a b • k b) =
      starφ (pullAlt (B : E7 →L[ℝ] E7) w) Models.four_add_three
        (pullAlt (B : E7 →L[ℝ] E7) D - τ • fderiv ℝ Theta (pullAlt (B : E7 →L[ℝ] E7) w) (pullAlt (B : E7 →L[ℝ] E7) (k a))) -
        τ • ∑ b, Mr a b • pullAlt (B : E7 →L[ℝ] E7) (k b) := by
  rw [bt_pullAlt_sub, bt_pullAlt_smul, ← csn_starφ_pullAlt hw B, bt_pullAlt_sub, bt_pullAlt_smul,
    fderiv_Theta_pullAlt hw B]
  simp only [Fin.sum_univ_seven, bt_pullAlt_add, bt_pullAlt_smul]

/-- **Pointwise transfer of the reduced error** to the standard frame. -/
theorem rfr_pt (I : ConstructionInput) {K : ℝ → ℝ} (S : ApproxSolution I (l4Inputs I) K) (τ : ℝ)
    (Mr : Matrix (Fin 7) (Fin 7) ℝ) (κf : Fin 7 → TauCeti.RoughForm 𝓘₇ I.sevenManifold.M ℝ 3)
    (hsm : ∀ b, TauCeti.IsSmoothForm 𝓘₇ ∞ (κf b)) (hR : 0 < I.P.R)
    (hκ : ∀ (b : Fin 7) (q : BulkCover I.D), atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) (κf b)) q =
      (1 - cutoff (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D q) / (2 * I.P.R))) • kForm I b q)
    (a : Fin 7) (p : BulkCover I.D) (hfar : 2 * Scales.rc I.P ≤ rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p))
    (hcut : 4 * I.P.R < rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p))
    (hpos : IsPositive (stdForm (cvec I.P (bulkProj I.D p)))) :
    formNorm (atPoint S.φ (bulkMap I p))
      (starφ (atPoint S.φ (bulkMap I p)) Models.four_add_three
        (atPoint (k := 4) (TauCeti.mextDeriv (κf a)) (bulkMap I p) -
          τ • fderiv ℝ Theta (atPoint S.φ (bulkMap I p)) (atPoint (k := 3) (κf a) (bulkMap I p))) -
        τ • ∑ b, Mr a b • atPoint (k := 3) (κf b) (bulkMap I p)) =
    formNorm (stdForm (cvec I.P (bulkProj I.D p)))
      (starφ (stdForm (cvec I.P (bulkProj I.D p))) Models.four_add_three
        (rfbS a (frameExp I.P (bulkProj I.D p) (Fval I (bulkProj I.D p))) (Scales.mt I.P) -
          τ • fderiv ℝ Theta (stdForm (cvec I.P (bulkProj I.D p))) (s8cK a)) -
        τ • ∑ b, Mr a b • s8cK b) := by
  have hωpos : IsPositive (atPoint S.φ (bulkMap I p)) := S.positive _
  obtain ⟨hd, -, hφ⟩ := rfr_facts I S (κf a) (hsm a) a hR (hκ a) p hfar hcut
  have hk : ∀ b, pullAlt ((rfrB I p : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (atPoint (k := 3) (κf b) (bulkMap I p)) =
      pullAlt (cofr I p) (s8cK b) := fun b => by
    obtain ⟨-, h2, -⟩ := rfr_facts I S (κf b) (hsm b) b hR (hκ b) p hfar hcut
    rw [h2, rfr_kForm]
  obtain ⟨Bc, hBc⟩ := bt_cofr_iso I p
  have hwpos := hpos
  -- left side
  have e1 := rfr_pull_err (atPoint S.φ (bulkMap I p)) hωpos (rfrB I p) τ Mr a
    (atPoint (k := 4) (TauCeti.mextDeriv (κf a)) (bulkMap I p)) (fun b => atPoint (k := 3) (κf b) (bulkMap I p))
  have e2 := rfr_pull_err (stdForm (cvec I.P (bulkProj I.D p))) hwpos Bc τ Mr a
    (rfbS a (frameExp I.P (bulkProj I.D p) (Fval I (bulkProj I.D p))) (Scales.mt I.P)) s8cK
  beta_reduce at e1
  rw [← sia_formNorm_natural hωpos (rfrB I p), e1, ← hφ, hd, hk a]
  simp only [hk]
  rw [rfc_dk I a p, bt_phiAdd_std, ← hBc]
  -- right side
  rw [← sia_formNorm_natural hwpos Bc, e2]

variable {Is : ℕ → ConstructionInput}

/-- The scale bound for `red_far`: `X + m ε log ≤ rb'`. -/
theorem rfr_key (D : G2Datum) (R : ℝ) (x : D.M) (mt : ℝ) (hτ : |D.τ₀| = 2 * mt) (hmt : 0 ≤ mt)
    (hr : D.gs ≤ D.r x) (hLb : 0 < D.Lb) :
    D.gs / min (D.r x) D.Lb ^ 2 + D.gs / D.LT / min (D.r x) D.Lb +
      mt * (D.gs / D.r x + D.gs / D.LT * Real.log (1 / (D.gs / D.LT))) +
      mt * (D.gs / D.LT * Real.log (1 / (D.gs / D.LT))) ≤ redBound' D R x := by
  have hgs := D.gs_pos
  have hLT : 0 < D.LT := hgs.trans D.gs_lt
  have hr0 : 0 < D.r x := lt_of_lt_of_le hgs hr
  have hρ : 0 < min (D.r x) D.Lb := lt_min hr0 hLb
  rw [one_div_div]
  unfold redBound' redBound G2Datum.ρ
  rw [hτ, max_eq_left hr]
  have h1 : D.gs / D.r x ≤ D.gs / min (D.r x) D.Lb :=
    div_le_div_of_nonneg_left hgs.le hρ (min_le_left _ _)
  have h2 : (0 : ℝ) ≤ if min (D.r x) D.Lb ≤ 4 * R then D.gs⁻¹ else 0 := by
    split_ifs
    · exact (inv_pos.2 hgs).le
    · exact le_rfl
  have h3 : 0 ≤ D.gs / D.LT * Real.log (D.LT / D.gs) :=
    mul_nonneg (div_nonneg hgs.le hLT.le) (Real.log_nonneg (by rw [le_div_iff₀ hgs]; linarith [D.gs_lt]))
  have h4 : 0 ≤ D.gs / min (D.r x) D.Lb := div_nonneg hgs.le hρ.le
  nlinarith [mul_le_mul_of_nonneg_left h1 hmt, mul_nonneg hmt h3, mul_nonneg hmt h4]

theorem rfr_arith (Cs CF Cc G1 c1 X0 Z mt E rb ext : ℝ) (hCs0 : 0 ≤ Cs) (hX0 : 0 ≤ X0) (hZ : 0 ≤ Z)
    (hE : 0 ≤ E) (hmt : 0 ≤ mt) (hG : G1 ≤ CF * (X0 + Z)) (hc : c1 ≤ |Cc| * E)
    (hrb : X0 + Z + mt * E ≤ rb) (hext : 0 ≤ ext) :
    Cs * (G1 + mt * c1) ≤ Cs * (|CF| + |Cc| + 1) * (rb + ext) := by
  have h1 : G1 ≤ |CF| * (X0 + Z) := hG.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (add_nonneg hX0 hZ))
  have h2 : mt * c1 ≤ |Cc| * (mt * E) := by
    have := mul_le_mul_of_nonneg_left hc hmt
    linarith
  have hmE : 0 ≤ mt * E := mul_nonneg hmt hE
  have hrb0 : 0 ≤ rb := le_trans (by positivity) hrb
  have hCF0 := abs_nonneg CF
  have hCc0 := abs_nonneg Cc
  have h3 : G1 + mt * c1 ≤ (|CF| + |Cc| + 1) * (rb + ext) := by
    nlinarith [mul_le_mul_of_nonneg_left hrb hCF0, mul_le_mul_of_nonneg_left hrb hCc0,
      mul_nonneg hCF0 hmE, mul_nonneg hCc0 (add_nonneg hX0 hZ), mul_nonneg (add_nonneg hCF0 (add_nonneg hCc0 zero_le_one)) hext]
  calc Cs * (G1 + mt * c1) ≤ Cs * ((|CF| + |Cc| + 1) * (rb + ext)) := mul_le_mul_of_nonneg_left h3 hCs0
    _ = _ := by ring

/-- **`red_far`** (statement of `ReducedSplit.red_far`, with `redErr`, `redBound''` unfolded). Open input underneath: `bt_beta_bound`. -/
theorem rfr_red_far (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3) (hκ : KernelSpec hI Sf κ) :
    ∃ (Mr : Matrix (Fin 7) (Fin 7) ℝ) (C : ℝ) (k₀ : ℕ), IsUnit Mr.det ∧ ∀ k, k₀ ≤ k → ∀ a (x : (Sf.datum hI k).M),
      (Sf.datum hI k).LT / 4 ≤ (Sf.datum hI k).r x →
      formNorm ((Sf.datum hI k).φ x)
        (starφ ((Sf.datum hI k).φ x) Models.four_add_three (atPoint (k := 4) ((Sf.datum hI k).P (κ k a)) x) -
          (Sf.datum hI k).τ₀ • ∑ b, Mr a b • atPoint (k := 3) (κ k b) x) ≤
        C * (redBound' (Sf.datum hI k) (Is (k + Sf.N₀)).P.R x +
          |(Sf.datum hI k).τ₀| * (if (Sf.datum hI k).ρ x ≤ (Sf.datum hI k).LT / 4 then 1 else 0)) := by
  obtain ⟨δ, Cs, hδ, hCs0, hstd⟩ := s8c_std_bound
  obtain ⟨CF, NF, hCF⟩ := rfd_F_frame hI hF
  obtain ⟨Cc, Nc, hCc⟩ := bt_cF_bound hI
  obtain ⟨Nz, hNz⟩ := bt_cvec_near hI hδ
  obtain ⟨NR, hNR⟩ := rff_R_lt hI
  obtain ⟨Ne, hεs⟩ := bt_eps_small hI (1 / 4) (by norm_num)
  obtain ⟨k₀, hk₀⟩ := bt_index_large (max (max (max (max NF Nc) Nz) NR) Ne) Sf.N₀
  refine ⟨s8cM, Cs * (|CF| + |Cc| + 1), k₀, s8cM_isUnit, fun k hk a x hx => ?_⟩
  have hN := hk₀ k hk
  obtain ⟨hN1234, hNe⟩ := max_le_iff.1 hN
  obtain ⟨hN123, hNR'⟩ := max_le_iff.1 hN1234
  obtain ⟨hN12, hNz'⟩ := max_le_iff.1 hN123
  obtain ⟨hNF, hNc⟩ := max_le_iff.1 hN12
  have hR16 := hNR _ hNR'
  have hRpos := (Is (k + Sf.N₀)).P.R_pos
  have hLT := (Is (k + Sf.N₀)).P.LT_pos
  have hgs := (Is (k + Sf.N₀)).P.gs_pos
  have hx' : (Is (k + Sf.N₀)).P.LT / 4 ≤ (Sf.datum hI k).r x := hx
  have hRr : (Is (k + Sf.N₀)).P.R < (Sf.datum hI k).r x := by linarith
  obtain ⟨p, rfl⟩ := bulkMap_onto (Is (k + Sf.N₀)) x hRr
  have hpb := bulkMap_radius (Is (k + Sf.N₀)) p
  have hrx : (Sf.datum hI k).r (bulkMap (Is (k + Sf.N₀)) p) = rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3
      (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D p) := hpb
  have hrmin : (Is (k + Sf.N₀)).P.LT / 4 ≤ rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3
      (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D p) := by rw [← hrx]; exact hx
  have hrmin64 : (Is (k + Sf.N₀)).P.LT / 64 ≤ rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3
      (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D p) := by linarith
  obtain ⟨hnear, -⟩ := hNz _ hNz' _ hrmin64
  have hballc : cvec (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p) ∈ Metric.ball (1 : Fin 4 → ℝ) δ := by
    rw [mem_ball_iff_norm]; exact hnear
  obtain ⟨hpos, hbound⟩ := hstd _ hballc
  have hmt := mt_pos (Is (k + Sf.N₀)).P
  have hτ : (Sf.datum hI k).τ₀ = -(2 * Scales.mt (Is (k + Sf.N₀)).P) := by
    show Scales.τ₀ (Is (k + Sf.N₀)).P = _
    unfold Scales.τ₀; ring
  -- transfer
  have hmain := rfr_pt (Is (k + Sf.N₀)) (Sf.S k) (Sf.datum hI k).τ₀ s8cM (fun b => κ k b)
    (fun b => (hκ k b).1) hRpos (fun b q => (hκ k b).2.1 q) a p (by unfold Scales.rc; linarith) (by linarith) hpos
  have hexp : formNorm ((Sf.datum hI k).φ (bulkMap (Is (k + Sf.N₀)) p))
        (starφ ((Sf.datum hI k).φ (bulkMap (Is (k + Sf.N₀)) p)) Models.four_add_three
          (atPoint (k := 4) ((Sf.datum hI k).P (κ k a)) (bulkMap (Is (k + Sf.N₀)) p)) -
          (Sf.datum hI k).τ₀ • ∑ b, s8cM a b • atPoint (k := 3) (κ k b) (bulkMap (Is (k + Sf.N₀)) p)) =
      formNorm (stdForm (cvec (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p)))
        (starφ (stdForm (cvec (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p))) Models.four_add_three
          (rfbS a (frameExp (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p)
            (Fval (Is (k + Sf.N₀)) (bulkProj (Is (k + Sf.N₀)).D p))) (Scales.mt (Is (k + Sf.N₀)).P) -
            (Sf.datum hI k).τ₀ • fderiv ℝ Theta (stdForm (cvec (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p)))
              (s8cK a)) -
          (Sf.datum hI k).τ₀ • ∑ b, s8cM a b • s8cK b) := hmain
  rw [hexp]
  have hb := hbound a (frameExp (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p)
    (Fval (Is (k + Sf.N₀)) (bulkProj (Is (k + Sf.N₀)).D p))) (Scales.mt (Is (k + Sf.N₀)).P) hmt.le
  have hb2 : formNorm (stdForm (cvec (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p)))
        (starφ (stdForm (cvec (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p))) Models.four_add_three
          (rfbS a (frameExp (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p)
            (Fval (Is (k + Sf.N₀)) (bulkProj (Is (k + Sf.N₀)).D p))) (Scales.mt (Is (k + Sf.N₀)).P) -
            (Sf.datum hI k).τ₀ • fderiv ℝ Theta (stdForm (cvec (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p)))
              (s8cK a)) -
          (Sf.datum hI k).τ₀ • ∑ b, s8cM a b • s8cK b) ≤
      Cs * (‖frameExp (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p)
            (Fval (Is (k + Sf.N₀)) (bulkProj (Is (k + Sf.N₀)).D p)) - F0s (Scales.mt (Is (k + Sf.N₀)).P)‖ +
        Scales.mt (Is (k + Sf.N₀)).P * ‖cvec (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p) - 1‖) := by
    rw [hτ]; exact hb
  refine hb2.trans ?_
  -- scale bookkeeping
  have hLb : 0 < Scales.Lb (Is (k + Sf.N₀)).P := by
    unfold Scales.Lb
    have := (Is (k + Sf.N₀)).P.L2_pos; have := (Is (k + Sf.N₀)).P.L3_pos
    positivity
  have hgl : (Is (k + Sf.N₀)).P.gs < (Is (k + Sf.N₀)).P.LT := fam_gs_lt hI _
  have hNe' : Ne ≤ ((k + Sf.N₀ : ℕ) : ℝ) := hNe
  obtain ⟨hε0, hε3, hεδ⟩ := hεs _ hNe'
  have hε : Scales.ε (Is (k + Sf.N₀)).P = (Is (k + Sf.N₀)).P.gs / (Is (k + Sf.N₀)).P.LT := rfl
  have hε4 := rff_eps_quarter hε0 hε3 hεδ
  have hgs4 : (Is (k + Sf.N₀)).P.gs ≤ (Is (k + Sf.N₀)).P.LT / 4 := by
    rw [hε] at hε4
    rw [div_le_iff₀ hLT] at hε4; linarith
  have hlog : 0 ≤ Real.log (1 / ((Is (k + Sf.N₀)).P.gs / (Is (k + Sf.N₀)).P.LT)) := by
    apply Real.log_nonneg
    rw [hε] at hε0
    rw [le_div_iff₀ hε0]
    have : (Is (k + Sf.N₀)).P.gs / (Is (k + Sf.N₀)).P.LT ≤ 1 := by
      rw [div_le_one hLT]; exact hgl.le
    linarith
  have hτabs : |(Sf.datum hI k).τ₀| = 2 * Scales.mt (Is (k + Sf.N₀)).P := by
    rw [hτ, abs_neg, abs_of_pos (by positivity)]
  have hrg : (Sf.datum hI k).gs ≤ (Sf.datum hI k).r (bulkMap (Is (k + Sf.N₀)) p) := by
    show (Is (k + Sf.N₀)).P.gs ≤ _
    linarith
  have hkey := rfr_key (Sf.datum hI k) (Is (k + Sf.N₀)).P.R (bulkMap (Is (k + Sf.N₀)) p) _ hτabs hmt.le hrg hLb
  have hF1 := hCF _ hNF (bulkProj (Is (k + Sf.N₀)).D p) hrmin
  have hF1' : ‖frameExp (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p)
        (Fval (Is (k + Sf.N₀)) (bulkProj (Is (k + Sf.N₀)).D p)) - F0s (Scales.mt (Is (k + Sf.N₀)).P)‖ ≤
      CF * (((Sf.datum hI k).gs / min ((Sf.datum hI k).r (bulkMap (Is (k + Sf.N₀)) p)) (Sf.datum hI k).Lb ^ 2 +
        (Sf.datum hI k).gs / (Sf.datum hI k).LT / min ((Sf.datum hI k).r (bulkMap (Is (k + Sf.N₀)) p)) (Sf.datum hI k).Lb) +
        Scales.mt (Is (k + Sf.N₀)).P * ((Sf.datum hI k).gs / (Sf.datum hI k).r (bulkMap (Is (k + Sf.N₀)) p) +
          (Sf.datum hI k).gs / (Sf.datum hI k).LT * Real.log (1 / ((Sf.datum hI k).gs / (Sf.datum hI k).LT)))) := by
    rw [hrx]; exact hF1
  have hc1 : ‖cvec (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p) - 1‖ ≤
      |Cc| * ((Sf.datum hI k).gs / (Sf.datum hI k).LT * Real.log (1 / ((Sf.datum hI k).gs / (Sf.datum hI k).LT))) := by
    have hnn : 0 ≤ |Cc| * ((Sf.datum hI k).gs / (Sf.datum hI k).LT * Real.log (1 / ((Sf.datum hI k).gs / (Sf.datum hI k).LT))) :=
      mul_nonneg (abs_nonneg _) (mul_nonneg (div_nonneg hgs.le hLT.le) hlog)
    refine (pi_norm_le_iff_of_nonneg hnn).2 fun F => ?_
    have h := hCc _ hNc _ hrmin64 F [] (by simp)
    simp only [efdIter, List.length_nil, pow_zero, mul_one] at h
    have e : (cvec (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p) - 1) F =
        cF (Is (k + Sf.N₀)).P (famOf F) (bulkProj (Is (k + Sf.N₀)).D p) - 1 := rfl
    rw [e]
    refine h.trans ?_
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg (div_nonneg hgs.le hLT.le) hlog)
  have hext : (0 : ℝ) ≤ |(Sf.datum hI k).τ₀| * (if (Sf.datum hI k).ρ (bulkMap (Is (k + Sf.N₀)) p) ≤ (Sf.datum hI k).LT / 4 then 1 else 0) :=
    mul_nonneg (abs_nonneg _) (by split_ifs <;> norm_num)
  have hlD : 0 ≤ Real.log (1 / ((Sf.datum hI k).gs / (Sf.datum hI k).LT)) := hlog
  have hρpos : 0 < min ((Sf.datum hI k).r (bulkMap (Is (k + Sf.N₀)) p)) (Sf.datum hI k).Lb :=
    lt_min (lt_of_lt_of_le hgs hrg) hLb
  refine rfr_arith Cs CF Cc _ _ _ _ _ _ _ _ hCs0 ?_ ?_ ?_ hmt.le hF1' hc1 ?_ hext
  · exact add_nonneg (div_nonneg hgs.le (sq_nonneg _)) (div_nonneg (div_nonneg hgs.le hLT.le) hρpos.le)
  · have h1 : 0 < (Sf.datum hI k).r (bulkMap (Is (k + Sf.N₀)) p) := lt_of_lt_of_le hgs hrg
    have := mul_nonneg hmt.le (add_nonneg (div_nonneg hgs.le h1.le) (mul_nonneg (div_nonneg hgs.le hLT.le) hlog))
    exact this
  · exact mul_nonneg (div_nonneg hgs.le hLT.le) hlog
  · exact hkey
end Approx
end EinsteinSmallDiameter
