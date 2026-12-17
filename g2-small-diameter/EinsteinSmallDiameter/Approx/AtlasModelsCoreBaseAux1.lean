import EinsteinSmallDiameter.Approx.AtlasModelsCoreCtx
import EinsteinSmallDiameter.Approx.AtlasModelsCoreScales
import EinsteinSmallDiameter.Approx.AtlasCptAux1
import EinsteinSmallDiameter.Approx.AtlasCptAux11
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxB1

/-!
# Helper lemmas for the core-model lemmas `coH_base`, `coC_base`, `coH_smooth`, `coC_smooth`, `coH_weight`, `coC_weight`

Everything here is generic: transport `ycast` along an equality of packages, the facts about `hHat`, `yRay`, `yCollapse`
(values, smoothness on ALL of `Y`), `ρ` at core points, the scales `coS`, `coK` at a core point, the tail inequality
`g_s (R + 1) < L_T/16` for `R ≤ coRX`, and smoothness of core charts into the core cover.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace CoreBaseAux

open Construction Existence Nil Models Construction.AHEndModel

local notation "𝓘₄" => 𝓘(ℝ, E4)

variable {Is : ℕ → ConstructionInput}

/-! ### Transport along equalities of packages -/

theorem ycast_r {A B : AtiyahHitchinData} (h : A = B) (y : A.Y) : B.r (ycast h y) = A.r y := by
  subst h; rfl

theorem ycast_symm_cancel {A B : AtiyahHitchinData} (h : A = B) (y : A.Y) : ycast h.symm (ycast h y) = y := by
  subst h; rfl

theorem ycast_cancel {A B : AtiyahHitchinData} (h : A = B) (y : B.Y) : ycast h (ycast h.symm y) = y := by
  subst h; rfl

theorem ycast_smooth {A B : AtiyahHitchinData} (h : A = B) : ContMDiff 𝓘₄ 𝓘₄ ∞ (ycast h) := by
  subst h; exact contMDiff_id

/-! ### `hHat` -/

theorem hHat_ge (AH : AtiyahHitchinData) (r : ℝ) : AH.R₁ + 1 ≤ hHat AH r := by
  unfold hHat
  have h1 := Real.smoothTransition.nonneg (r - AH.R₁ - 1)
  by_cases hx : r - AH.R₁ - 1 ≤ 0
  · rw [Real.smoothTransition.zero_of_nonpos hx]; linarith
  · have := mul_nonneg h1 (le_of_lt (not_le.1 hx))
    linarith

theorem hHat_le (AH : AtiyahHitchinData) (r : ℝ) : hHat AH r ≤ max r (AH.R₁ + 2) := by
  unfold hHat
  by_cases hx : r - AH.R₁ - 1 ≤ 0
  · rw [Real.smoothTransition.zero_of_nonpos hx]
    have := le_max_right r (AH.R₁ + 2); linarith
  · have h1 := Real.smoothTransition.le_one (r - AH.R₁ - 1)
    have h2 := Real.smoothTransition.nonneg (r - AH.R₁ - 1)
    have : Real.smoothTransition (r - AH.R₁ - 1) * (r - AH.R₁ - 1) ≤ r - AH.R₁ - 1 := by
      nlinarith [not_le.1 hx]
    have := le_max_left r (AH.R₁ + 2); linarith

theorem hHat_of_ge (AH : AtiyahHitchinData) {r : ℝ} (h : AH.R₁ + 2 ≤ r) : hHat AH r = r := by
  unfold hHat
  rw [Real.smoothTransition.one_of_one_le (by linarith)]; ring

theorem hHat_of_le (AH : AtiyahHitchinData) {r : ℝ} (h : r ≤ AH.R₁ + 1) : hHat AH r = AH.R₁ + 1 := by
  unfold hHat
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; ring

theorem hHat_contDiff (AH : AtiyahHitchinData) : ContDiff ℝ ∞ (hHat AH) := by
  have h1 : ContDiff ℝ ∞ (fun r : ℝ => r - AH.R₁ - 1) := by fun_prop
  have h2 : ContDiff ℝ ∞ (fun r : ℝ => Real.smoothTransition (r - AH.R₁ - 1)) :=
    Real.smoothTransition.contDiff.comp h1
  unfold hHat
  exact contDiff_const.add (h2.mul h1)

/-- `|ĥ(r) − max(r, 1)| ≤ R₁ + 2` for `r ≥ 0`. -/
theorem hHat_sub_max_le (AH : AtiyahHitchinData) {r : ℝ} (hr : 0 ≤ r) :
    |hHat AH r - max r 1| ≤ AH.R₁ + 2 := by
  have h2 := AH.two_lt_R₁
  by_cases h : AH.R₁ + 2 ≤ r
  · rw [hHat_of_ge AH h, max_eq_left (by linarith)]; simp; linarith
  · push_neg at h
    have h1 := hHat_ge AH r
    have h3 := hHat_le AH r
    rw [max_eq_right (by linarith)] at h3
    have h4 : 1 ≤ max r 1 := le_max_right _ _
    have h5 : max r 1 ≤ AH.R₁ + 2 := max_le h.le (by linarith)
    rw [abs_le]; constructor <;> linarith

/-! ### `r_Y` is smooth on the end, `yRay`, `yCollapse` -/

theorem r_contMDiffAt (AH : AtiyahHitchinData) (y : AH.Y) (hy : AH.R₁ < AH.r y) :
    ContMDiffAt 𝓘₄ 𝓘(ℝ, ℝ) ∞ AH.r y := by
  obtain ⟨z, hz, rfl⟩ := AH.endMap_surj y hy
  have := AHEndAux.r_rpow_contMDiffAt AH (-1) z hz
  simpa only [neg_neg, Real.rpow_one] using this

theorem hHat_r_contMDiff (AH : AtiyahHitchinData) : ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) ∞ (fun y : AH.Y => hHat AH (AH.r y)) := by
  intro y
  by_cases hy : AH.R₁ < AH.r y
  · exact ((hHat_contDiff AH).contMDiff.contMDiffAt).comp y (r_contMDiffAt AH y hy)
  · push_neg at hy
    have hev : ∀ᶠ y' in 𝓝 y, AH.r y' < AH.R₁ + 1 :=
      (AH.r_continuous.continuousAt).eventually (Iio_mem_nhds (by linarith))
    refine (contMDiffAt_const (c := AH.R₁ + 1)).congr_of_eventuallyEq ?_
    filter_upwards [hev] with y' hy'
    exact hHat_of_le AH hy'.le

theorem sqrt_div_contDiffAt (c ρ : ℝ) (hc : 0 < c) (hρ : 0 < ρ) :
    ContDiffAt ℝ ∞ (fun ρ' : ℝ => Real.sqrt (ρ' / c)) ρ :=
  ((contDiff_id.div_const c).contDiffAt).sqrt (div_pos hρ hc).ne'

theorem sqNorm_yRay_arg (z : C2) (hz : 0 < sqNorm z) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    sqNorm (Real.sqrt (ρ / sqNorm z) • z) = ρ := by
  rw [AHEndAux.sqNorm_smul, Real.sq_sqrt (by positivity)]
  field_simp

theorem r_yRay (AH : AtiyahHitchinData) (z : C2) (hz : 0 < sqNorm z) {ρ : ℝ} (hρ : AH.R₁ < ρ) :
    AH.r (yRay AH z ρ) = ρ := by
  unfold yRay
  have h0 : 0 ≤ ρ := by linarith [AH.two_lt_R₁]
  rw [AH.r_endMap _ (by rw [sqNorm_yRay_arg z hz h0]; exact hρ), sqNorm_yRay_arg z hz h0]

theorem yRay_contMDiffAt (AH : AtiyahHitchinData) (z : C2) (hz : 0 < sqNorm z) {ρ : ℝ} (hρ : AH.R₁ < ρ) :
    ContMDiffAt 𝓘(ℝ, ℝ) 𝓘₄ ∞ (yRay AH z) ρ := by
  have h0 : 0 < ρ := by linarith [AH.two_lt_R₁]
  have hin : AH.R₁ < sqNorm (Real.sqrt (ρ / sqNorm z) • z) := by
    rw [sqNorm_yRay_arg z hz h0.le]; exact hρ
  have hopen : IsOpen {w : C2 | AH.R₁ < sqNorm w} := isOpen_lt continuous_const AHEndAux.sqNorm_cont
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, C2) ∞ (fun ρ' : ℝ => Real.sqrt (ρ' / sqNorm z) • z) ρ :=
    (((sqrt_div_contDiffAt _ ρ hz h0).smul contDiffAt_const).contMDiffAt)
  have h2 : ContMDiffAt 𝓘(ℝ, C2) 𝓘₄ ∞ AH.endMap (Real.sqrt (ρ / sqNorm z) • z) :=
    (AH.endMap_smooth _ hin).contMDiffAt (hopen.mem_nhds hin)
  exact h2.comp ρ h1

/-- `yCollapse` is smooth on all of `Y`, provided the stretch factor is `≥ 1` and the ray is genuine. -/
theorem yCollapse_contMDiff (AH : AtiyahHitchinData) (z : C2) (hz : 0 < sqNorm z) {lam : ℝ} (hlam : 1 ≤ lam) :
    ContMDiff 𝓘₄ 𝓘₄ ∞ (yCollapse AH z lam) := by
  intro y
  have hge : AH.R₁ < lam * hHat AH (AH.r y) := by
    have := hHat_ge AH (AH.r y)
    have := mul_le_mul_of_nonneg_right hlam (by linarith [AH.two_lt_R₁] : (0:ℝ) ≤ hHat AH (AH.r y))
    linarith [AH.two_lt_R₁]
  have h1 : ContMDiffAt 𝓘₄ 𝓘(ℝ, ℝ) ∞ (fun y' : AH.Y => lam * hHat AH (AH.r y')) y :=
    (contMDiffAt_const.mul (hHat_r_contMDiff AH y))
  exact (yRay_contMDiffAt AH z hz hge).comp y h1

theorem r_yCollapse (AH : AtiyahHitchinData) (z : C2) (hz : 0 < sqNorm z) {lam : ℝ} (hlam : 1 ≤ lam) (y : AH.Y) :
    AH.r (yCollapse AH z lam y) = lam * hHat AH (AH.r y) := by
  have := hHat_ge AH (AH.r y)
  have := mul_le_mul_of_nonneg_right hlam (by linarith [AH.two_lt_R₁] : (0:ℝ) ≤ hHat AH (AH.r y))
  exact r_yRay AH z hz (by linarith [AH.two_lt_R₁])

/-! ### `ρ` at core points, `coS`, `coK` -/

theorem Lb_ge (P : Params) : 4 * P.LT ≤ Scales.Lb P := by
  unfold Scales.Lb
  have h2 := P.L2_ge
  have h3 := P.L3_ge
  have hl := P.LT_pos
  apply Real.le_sqrt_of_sq_le
  nlinarith

theorem gs_max {g : ℝ} (hg : 0 ≤ g) (r : ℝ) : max (g * r) g = g * max r 1 := by
  rw [mul_max_of_nonneg _ _ hg, mul_one]

theorem rhoI_core_eq (N : ℕ) (F : Fam) (q' : CoreCover (Is N).P (Is N).AH)
    (h : (Is N).P.gs * max ((Is N).AH.r q'.1.2) 1 ≤ Scales.Lb (Is N).P) :
    rhoI (Is N) (coreMap (Is N) F q') = (Is N).P.gs * max ((Is N).AH.r q'.1.2) 1 := by
  have hg := (Is N).P.gs_pos
  unfold rhoI
  rw [coreMap_radius, gs_max hg.le]
  exact min_eq_left h

/-- At a core point with `ρ ≤ L_T/32`: `s = ρ(x) = g_s max(r_Y(y_x), 1)`. -/
theorem coS_eq (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (F : Fam)
    (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH)
    (hρ : (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) ≤ (Sf.datum hI k).LT / 32) :
    coS hI Sf k F q = (Is (k + Sf.N₀)).P.gs * max ((Is (k + Sf.N₀)).AH.r q.1.2) 1 := by
  have hg := (Is (k + Sf.N₀)).P.gs_pos
  have hLb := Lb_ge (Is (k + Sf.N₀)).P
  have hLT := (Is (k + Sf.N₀)).P.LT_pos
  have e : coS hI Sf k F q = rhoI (Is (k + Sf.N₀)) (coreMap (Is (k + Sf.N₀)) F q) := rfl
  have hρ' : rhoI (Is (k + Sf.N₀)) (coreMap (Is (k + Sf.N₀)) F q) ≤ (Is (k + Sf.N₀)).P.LT / 32 := hρ
  rw [e]
  have hle : (Is (k + Sf.N₀)).P.gs * max ((Is (k + Sf.N₀)).AH.r q.1.2) 1 ≤ Scales.Lb (Is (k + Sf.N₀)).P := by
    by_contra hlt
    push_neg at hlt
    unfold rhoI at hρ'
    rw [coreMap_radius, gs_max hg.le] at hρ'
    rw [min_eq_right hlt.le] at hρ'
    linarith
  exact rhoI_core_eq (Is := Is) (k + Sf.N₀) F q hle

theorem coK_eq (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (F : Fam)
    (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH)
    (hρ : (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) ≤ (Sf.datum hI k).LT / 32) :
    coK hI Sf k F q = 1 / max ((Is (k + Sf.N₀)).AH.r q.1.2) 1 := by
  have hg := (Is (k + Sf.N₀)).P.gs_pos
  have hm : 0 < max ((Is (k + Sf.N₀)).AH.r q.1.2) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  unfold coK
  rw [coS_eq hI Sf k F q hρ]
  field_simp

/-! ### The tail inequality -/

theorem coRX_pow_eight (Sf : SolFamily Is) (k : ℕ) :
    (Is (k + Sf.N₀)).P.gs * coRX Sf k ^ 8 = (Is (k + Sf.N₀)).P.LT := by
  have hg := (Is (k + Sf.N₀)).P.gs_pos
  have hl := (Is (k + Sf.N₀)).P.LT_pos
  unfold coRX coRatio
  have h0 : 0 ≤ ((Is (k + Sf.N₀)).P.gs / (Is (k + Sf.N₀)).P.LT)⁻¹ := by positivity
  have : (((Is (k + Sf.N₀)).P.gs / (Is (k + Sf.N₀)).P.LT)⁻¹ ^ (1 / 8 : ℝ)) ^ 8 =
      ((Is (k + Sf.N₀)).P.gs / (Is (k + Sf.N₀)).P.LT)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0]; norm_num
  rw [this]; field_simp

/-- Tail: `coRX ≥ 4`, `R ≤ coRX` give `g_s (R + 1) < L_T/16`. -/
theorem gs_mul_lt (Sf : SolFamily Is) (k : ℕ) (h4 : 4 ≤ coRX Sf k) {R : ℝ} (hR : R ≤ coRX Sf k) :
    (Is (k + Sf.N₀)).P.gs * (R + 1) < (Is (k + Sf.N₀)).P.LT / 16 := by
  have hg := (Is (k + Sf.N₀)).P.gs_pos
  have e := coRX_pow_eight Sf k
  set c := coRX Sf k
  have h7 : (4 : ℝ) ^ 7 ≤ c ^ 7 := pow_le_pow_left₀ (by norm_num) h4 7
  have h8 : c ^ 8 = c ^ 7 * c := by ring
  have h9 : 16 * (c + 1) < c ^ 8 := by rw [h8]; nlinarith
  have : (Is (k + Sf.N₀)).P.gs * (16 * (R + 1)) < (Is (k + Sf.N₀)).P.gs * c ^ 8 :=
    mul_lt_mul_of_pos_left (by linarith) hg
  linarith

/-- The tail threshold of the core lemmas: from some member on, `coRX ≥ 4` (uses lemma `coRX_ge` of `AtlasModelsCoreScales`). -/
theorem co_tail (hI : FamilyScales Is) : ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ → ∀ k, 4 ≤ coRX Sf k :=
  coRX_ge hI 4

/-! ### Smoothness of core charts into the core cover -/

/-- A map `p ↦ coreMap F (toCoreCover d (g p, h p))` is smooth when `g, h` are smooth and the points stay in the cover. -/
theorem coreChart_smooth (I : ConstructionInput) (F : Fam) (d : CoreCover I.P I.AH) {g : E7 → E3}
    {h : E7 → I.AH.Y} (hg : ContDiff ℝ ∞ g) (hh : ContMDiff 𝓘(ℝ, E7) 𝓘₄ ∞ h)
    (hin : ∀ p, (g p, h p) ∈ coreCoverOpens I.P I.AH) :
    ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (fun p => coreMap I F (toCoreCover I d (g p, h p))) := by
  have hy : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (fun p => (g p, h p) : E7 → E3 × I.AH.Y) := by
    intro x
    rw [core_contMDiffAt_iff']
    exact hg.contMDiff.contMDiffAt.prodMk (hh x)
  let f : E7 → CoreCover I.P I.AH := fun p => ⟨_, hin p⟩
  have hf : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ f :=
    (ContMDiff.subtypeVal_comp_iff (coreCoverOpens I.P I.AH) f).1 hy
  have : (fun p => coreMap I F (toCoreCover I d (g p, h p))) = fun p => coreMap I F (f p) := by
    funext p
    simp only [toCoreCover]
    rw [dif_pos (hin p)]
  rw [this]
  exact (coreMap_smooth I F).comp hf

theorem toCoreCover_val (I : ConstructionInput) (d : CoreCover I.P I.AH) {y : E3 × I.AH.Y}
    (hy : y ∈ coreCoverOpens I.P I.AH) : (toCoreCover I d y).1 = y := by
  simp only [toCoreCover]
  rw [dif_pos hy]

/-- The `N`-argument of a core chart is smooth in `p`. -/
theorem nArg_contDiff (P : Params) (n : E3) (s : ℝ) (t₀ : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ ∞ (fun p : E7 => nMul n (nScale P s (t₀ + tProj p))) :=
  acpt_contDiff_nMul contDiff_const
    (acpt_contDiff_nScale _ contDiff_const (contDiff_const.add tProj.contDiff))

end CoreBaseAux
end Approx
end EinsteinSmallDiameter
