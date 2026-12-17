import EinsteinSmallDiameter.Approx.ReducedFarA
import EinsteinSmallDiameter.Approx.ReducedFarC
import EinsteinSmallDiameter.Approx.ReducedFarD
import EinsteinSmallDiameter.Approx.ReducedFarE
import EinsteinSmallDiameter.Approx.ReducedParts
import EinsteinSmallDiameter.Approx.Verify

/-!
# `kd_far`: assembly

`rff_kd_far` is the statement of `ReducedSplit.kd_far` (from `rfa_formNorm_add`, `rfc_dk_frame`, `rfd_F_frame`, `rfe_pt`;
the input underneath is `bt_beta_bound`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter

namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil BulkTorsion

variable {Is : ℕ → ConstructionInput}

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- Scale bookkeeping, far region (same statement as `ReducedFarSkel.kdf_scale_far`). -/
theorem rff_scale_far (gs LT Lb r mt : ℝ) (hgs : 0 < gs) (hgl : gs < LT) (hgs4 : gs ≤ LT / 4) (hr : LT / 4 ≤ r)
    (hlog : 0 ≤ Real.log (1 / (gs / LT))) (hLb : 0 < Lb) (hmt : 0 ≤ mt) :
    gs / min r Lb ^ 2 + gs / LT / min r Lb + mt * (gs / r + gs / LT * Real.log (1 / (gs / LT))) + mt ≤
      (2 * mt) * (gs / LT * Real.log (1 / (gs / LT)) + gs / min (max r gs) Lb) + gs / min (max r gs) Lb ^ 2 +
        gs / LT / min (max r gs) Lb + 2 * mt := by
  have hLT : 0 < LT := hgs.trans hgl
  have hrg : gs ≤ r := by linarith
  have hm : max r gs = r := max_eq_left hrg
  rw [hm]
  have hr0 : 0 < r := by linarith
  have h1 : gs / r ≤ gs / min r Lb := div_le_div_of_nonneg_left hgs.le (lt_min hr0 hLb) (min_le_left _ _)
  have h2 : 0 ≤ gs / LT * Real.log (1 / (gs / LT)) := mul_nonneg (div_nonneg hgs.le hLT.le) hlog
  have h3 : 0 ≤ gs / min r Lb := div_nonneg hgs.le (lt_min hr0 hLb).le
  nlinarith [mul_le_mul_of_nonneg_left h1 hmt, mul_nonneg hmt h2, mul_nonneg hmt h3]

/-- For large members `16 R < L_T`. -/
theorem rff_R_lt (hI : FamilyScales Is) : ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ N → 16 * (Is N).P.R < (Is N).P.LT := by
  obtain ⟨R₁, hR₁, hRe⟩ := hI.R_eq
  obtain ⟨Ne, hεs⟩ := bt_eps_small hI (1 / (32 * R₁)) (by positivity)
  refine ⟨Ne, fun N hN => ?_⟩
  obtain ⟨hε0, hε3, hεδ⟩ := hεs N hN
  have hlog : 1 ≤ Real.log (1 / Scales.ε (Is N).P) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h3 : (3 : ℝ) ≤ 1 / Scales.ε (Is N).P := by
      rw [le_div_iff₀ hε0]; linarith
    have := Real.exp_one_lt_d9
    linarith
  have hε : Scales.ε (Is N).P ≤ 1 / (32 * R₁) := by
    have : Scales.ε (Is N).P ≤ Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) := by nlinarith
    exact this.trans hεδ
  have hLT := (Is N).P.LT_pos
  have hgsε : (Is N).P.gs = Scales.ε (Is N).P * (Is N).P.LT := by
    unfold Scales.ε; field_simp
  rw [hRe N, hgsε]
  have : 32 * R₁ * Scales.ε (Is N).P ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hε (by positivity : (0 : ℝ) ≤ 32 * R₁)
    rwa [show 32 * R₁ * (1 / (32 * R₁)) = 1 by field_simp] at this
  nlinarith [mul_pos hR₁ hε0, mul_pos (mul_pos hR₁ hε0) hLT]


/-- Arithmetic of the far region. -/
theorem rff_arith (gs LT Lb r mt CF Cn Cd Fn sn : ℝ) (hgs : 0 < gs) (hgl : gs < LT) (hgs4 : gs ≤ LT / 4)
    (hr : LT / 4 ≤ r) (hlog : 0 ≤ Real.log (1 / (gs / LT))) (hLb : 0 < Lb) (hmt : 0 ≤ mt)
    (hCn : 0 ≤ Cn) (hCd : 0 ≤ Cd) (hs : sn ≤ Cd * (Fn + mt))
    (hF : Fn ≤ CF * (gs / min r Lb ^ 2 + gs / LT / min r Lb + mt * (gs / r + gs / LT * Real.log (1 / (gs / LT))))) :
    Cn * sn ≤ Cn * Cd * (|CF| + 1) * ((2 * mt) * (gs / LT * Real.log (1 / (gs / LT)) + gs / min (max r gs) Lb) +
      gs / min (max r gs) Lb ^ 2 + gs / LT / min (max r gs) Lb + 2 * mt) := by
  have hsc := rff_scale_far gs LT Lb r mt hgs hgl hgs4 hr hlog hLb hmt
  have hLT : 0 < LT := hgs.trans hgl
  have hr0 : 0 < r := by linarith
  have hX : 0 ≤ gs / min r Lb ^ 2 + gs / LT / min r Lb + mt * (gs / r + gs / LT * Real.log (1 / (gs / LT))) := by
    have : 0 < min r Lb := lt_min hr0 hLb
    have h2 : 0 ≤ gs / LT * Real.log (1 / (gs / LT)) := mul_nonneg (div_nonneg hgs.le hLT.le) hlog
    positivity
  have h1 : Fn + mt ≤ (|CF| + 1) * (gs / min r Lb ^ 2 + gs / LT / min r Lb +
      mt * (gs / r + gs / LT * Real.log (1 / (gs / LT))) + mt) := by
    nlinarith [le_abs_self CF, abs_nonneg CF]
  have h2 : sn ≤ Cd * ((|CF| + 1) * (gs / min r Lb ^ 2 + gs / LT / min r Lb +
      mt * (gs / r + gs / LT * Real.log (1 / (gs / LT))) + mt)) :=
    hs.trans (mul_le_mul_of_nonneg_left h1 hCd)
  have h3 := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsc (by positivity : (0 : ℝ) ≤ |CF| + 1)) hCd)) hCn
  calc Cn * sn ≤ _ := h3
    _ = _ := by ring

/-- The scale bound in terms of `redBound'`. -/
theorem rff_key (D : G2Datum) (R : ℝ) (x : D.M) (mt : ℝ) (hτ : |D.τ₀| = 2 * mt) :
    (2 * mt) * (D.gs / D.LT * Real.log (1 / (D.gs / D.LT)) + D.gs / min (max (D.r x) D.gs) D.Lb) +
      D.gs / min (max (D.r x) D.gs) D.Lb ^ 2 +
      D.gs / D.LT / min (max (D.r x) D.gs) D.Lb + 2 * mt ≤ redBound' D R x + |D.τ₀| := by
  unfold redBound' redBound G2Datum.ρ
  rw [hτ, one_div_div]
  have : (0 : ℝ) ≤ if min (max (D.r x) D.gs) D.Lb ≤ 4 * R then D.gs⁻¹ else 0 := by
    split_ifs
    · exact (inv_pos.2 D.gs_pos).le
    · exact le_rfl
  linarith


/-- `ε ≤ 1/4` from the bounds of `bt_eps_small` with `δ = 1/4`. -/
theorem rff_eps_quarter {ε : ℝ} (h0 : 0 < ε) (h3 : ε ≤ 1 / 3) (hδ : ε * Real.log (1 / ε) ≤ 1 / 4) : ε ≤ 1 / 4 := by
  have hlog : 1 ≤ Real.log (1 / ε) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h3' : (3 : ℝ) ≤ 1 / ε := by
      rw [le_div_iff₀ h0]; linarith
    have := Real.exp_one_lt_d9
    linarith
  nlinarith

/-- **`kd_far`** (statement of `ReducedSplit.kd_far`; input underneath: `bt_beta_bound`). -/
theorem rff_kd_far (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3) (hκ : KernelSpec hI Sf κ) :
    ∃ (C : ℝ) (k₀ : ℕ), ∀ k, k₀ ≤ k → ∀ a (x : (Sf.datum hI k).M), (Sf.datum hI k).LT / 4 ≤ (Sf.datum hI k).r x →
      formNorm ((Sf.datum hI k).φ x) (atPoint (k := 4) (TauCeti.mextDeriv (κ k a)) x) ≤
        C * (redBound' (Sf.datum hI k) (Is (k + Sf.N₀)).P.R x + |(Sf.datum hI k).τ₀|) := by
  obtain ⟨Cd, hCd0, hCd⟩ := rfc_dk_frame
  obtain ⟨CF, NF, hCF⟩ := rfd_F_frame hI hF
  obtain ⟨Cn, Nn, hCn0, hCn⟩ := rfa_formNorm_add hI
  obtain ⟨NR, hNR⟩ := rff_R_lt hI
  obtain ⟨Ne, hεs⟩ := bt_eps_small hI (1 / 4) (by norm_num)
  obtain ⟨k₀, hk₀⟩ := bt_index_large (max (max (max NF Nn) NR) Ne) Sf.N₀
  refine ⟨Cn * Cd * (|CF| + 1), k₀, fun k hk a x hx => ?_⟩
  have hN := hk₀ k hk
  obtain ⟨hN123, hNe⟩ := max_le_iff.1 hN
  obtain ⟨hN12, hNR'⟩ := max_le_iff.1 hN123
  obtain ⟨hNF, hNn⟩ := max_le_iff.1 hN12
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
  have htr := rfe_pt (Is (k + Sf.N₀)) (Sf.S k) (κ k a) (hκ k a).1 a hRpos (hκ k a).2.1 p
    (by unfold Scales.rc; linarith) (by linarith)
  have hgoal : formNorm ((Sf.datum hI k).φ (bulkMap (Is (k + Sf.N₀)) p))
      (atPoint (k := 4) (TauCeti.mextDeriv (κ k a)) (bulkMap (Is (k + Sf.N₀)) p)) =
      formNorm (atPoint (phiAdd (Is (k + Sf.N₀))) p) (atPoint (k := 4) (TauCeti.mextDeriv
        (fun q : BulkCover (Is (k + Sf.N₀)).D => kForm (Is (k + Sf.N₀)) a q :
          TauCeti.RoughForm 𝓘₇ (BulkCover (Is (k + Sf.N₀)).D) ℝ 3)) p) := htr
  rw [hgoal]
  obtain ⟨s, hs, hsn⟩ := hCd (Is (k + Sf.N₀)) a p
  rw [hs]
  refine (hCn _ hNn p hrmin s).trans ?_
  have hF1 := hCF _ hNF (bulkProj (Is (k + Sf.N₀)).D p) hrmin
  have hNe' : Ne ≤ ((k + Sf.N₀ : ℕ) : ℝ) := hNe
  obtain ⟨hε0, hε3, hεδ⟩ := hεs _ hNe'
  have hLb : 0 < Scales.Lb (Is (k + Sf.N₀)).P := by
    unfold Scales.Lb
    have := (Is (k + Sf.N₀)).P.L2_pos; have := (Is (k + Sf.N₀)).P.L3_pos
    positivity
  have hmt := mt_pos (Is (k + Sf.N₀)).P
  have hgl : (Is (k + Sf.N₀)).P.gs < (Is (k + Sf.N₀)).P.LT := fam_gs_lt hI _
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
  have hτ : |(Sf.datum hI k).τ₀| = 2 * Scales.mt (Is (k + Sf.N₀)).P := by
    show |Scales.τ₀ (Is (k + Sf.N₀)).P| = _
    unfold Scales.τ₀
    rw [show (-2 * Scales.mt (Is (k + Sf.N₀)).P) = -(2 * Scales.mt (Is (k + Sf.N₀)).P) by ring, abs_neg,
      abs_of_pos (by positivity)]
  have hkey := rff_key (Sf.datum hI k) (Is (k + Sf.N₀)).P.R (bulkMap (Is (k + Sf.N₀)) p) _ hτ
  have hA := rff_arith (Is (k + Sf.N₀)).P.gs (Is (k + Sf.N₀)).P.LT (Scales.Lb (Is (k + Sf.N₀)).P)
    ((Sf.datum hI k).r (bulkMap (Is (k + Sf.N₀)) p)) (Scales.mt (Is (k + Sf.N₀)).P) CF Cn Cd _ ‖s‖ hgs hgl hgs4
    (by rw [hrx]; exact hrmin) hlog hLb hmt.le hCn0 hCd0 hsn (by rw [hrx]; exact hF1)
  refine hA.trans ?_
  exact mul_le_mul_of_nonneg_left (hkey.trans (le_of_eq (by rfl))) (by positivity)

end Approx
end EinsteinSmallDiameter
