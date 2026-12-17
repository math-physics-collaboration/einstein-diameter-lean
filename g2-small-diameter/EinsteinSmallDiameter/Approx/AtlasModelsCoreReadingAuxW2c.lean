import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingAuxW2b

/-!
# AtlasModelsCoreReadingAuxW2c: `coRA_prod_reading` (lemma CR-5)

Exact identity (checked in Lean, `w2_reading_core`, `w2_coreReading`, `w2_diff`): for every `p ∈ E7`,
`s⁻³ Φ^*φ_prod(p) − coreReading(p) = −κ²(c p² + c t₀¹) dt³ ∧ Ŵ₀(p)`, `κ = g_s/s`, `c = s L_T/(L₂L₃)`, `t₀¹ = t₀ 1`.
The theorem `coRA_prod_reading_W2` has the statement of `CoreReadingA5.coRA_prod_reading`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace CoreReadingW2

open Construction Existence Nil Models Construction.AHEndModel Phi1RR2 CoreReadingA2 AtlasCpt15 AtlasCpt22 ShellReduceAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

variable {Is : ℕ → ConstructionInput}

theorem ycast_r' {A B : AtiyahHitchinData} (h : A = B) (y : B.Y) : A.r (ycast h.symm y) = B.r y := by
  subst h; rfl

theorem ycast_comp_smooth {A B : AtiyahHitchinData} (h : A = B) {f : E4 → B.Y} (hf : ContMDiff 𝓘₄ 𝓘₄ ∞ f) :
    ContMDiff 𝓘₄ 𝓘₄ ∞ (fun w ↦ ycast h.symm (f w)) := by
  subst h; exact hf

/-- The `E3`-part of the model chart: `nMul n (nScale s (t₀ + tProj p)) = a' + chartT n s p`, with `a' = nMul n (nScale s t₀)`. -/
theorem w2_E3_part (P : Params) (n : E3) (s : ℝ) (t₀ : EuclideanSpace ℝ (Fin 3)) (p : E7) :
    nMul n (nScale P s (t₀ + tProj p)) = nMul n (nScale P s t₀) + chartT P n s p := by
  have hT := P.LT_pos.ne'
  have h2 := P.L2_pos.ne'
  have h3 := P.L3_pos.ne'
  ext i
  fin_cases i <;>
  simp [nMul, nScale, chartT, nMulL, lamScale, coRA_tProj_apply] <;>
  field_simp <;> ring

theorem w2_a1 (P : Params) (n : E3) (s : ℝ) (t₀ : EuclideanSpace ℝ (Fin 3)) :
    (nMul n (nScale P s t₀)) 1 = n 1 + s * t₀ 1 / P.L2 := by
  simp [nMul, nScale]

/-- **The honest chart is a `rawChart` with shifted base point, exactly, and never junk.** -/
theorem w2_chart_val (I : ConstructionInput) (d : CoreCover I.P I.AH) (n : E3) (s : ℝ)
    (t₀ : EuclideanSpace ℝ (Fin 3)) (g : E4 → I.AH.Y) (hr : ∀ w, I.P.gs * I.AH.r (g w) < I.P.r1) (p : E7) :
    (coRA_chart I d n s t₀ g p).1 = rawChart I.AH (nMul n (nScale I.P s t₀)) (chartT I.P n s) g p := by
  unfold coRA_chart toCoreCover
  have hin : (nMul n (nScale I.P s (t₀ + tProj p)), g (wProj p)) ∈ coreCoverOpens I.P I.AH := hr _
  rw [dif_pos hin]
  unfold rawChart
  rw [w2_E3_part]

theorem w2_chart_smooth (I : ConstructionInput) (d : CoreCover I.P I.AH) (n : E3) (s : ℝ)
    (t₀ : EuclideanSpace ℝ (Fin 3)) (g : E4 → I.AH.Y) (hg : ContMDiff 𝓘₄ 𝓘₄ ∞ g)
    (hr : ∀ w, I.P.gs * I.AH.r (g w) < I.P.r1) :
    ContMDiff 𝓘₇ 𝓘₇ ∞ (coRA_chart I d n s t₀ g) := by
  have hy : ContMDiff 𝓘₇ 𝓘₇ ∞ (rawChart I.AH (nMul n (nScale I.P s t₀)) (chartT I.P n s) g) :=
    fun p ↦ rawChart_contMDiffAt I.AH _ _ g p (hg (wProj p))
  have hin : ∀ p : E7, rawChart I.AH (nMul n (nScale I.P s t₀)) (chartT I.P n s) g p ∈ coreCoverOpens I.P I.AH := by
    intro p
    have : (nMul n (nScale I.P s (t₀ + tProj p)), g (wProj p)) ∈ coreCoverOpens I.P I.AH := hr _
    unfold rawChart
    rw [← w2_E3_part]
    exact this
  let f : E7 → CoreCover I.P I.AH := fun v ↦ ⟨_, hin v⟩
  have hf : ContMDiff 𝓘₇ 𝓘₇ ∞ f := (ContMDiff.subtypeVal_comp_iff (coreCoverOpens I.P I.AH) f).1 hy
  have : coRA_chart I d n s t₀ g = f := by
    funext v
    apply Subtype.ext
    exact w2_chart_val I d n s t₀ g hr v
  rw [this]; exact hf

/-- **Reading of `φ_prod` in the honest model chart (exact).** -/
theorem w2_reading_core (I : ConstructionInput) (d : CoreCover I.P I.AH) (n : E3) {s : ℝ} (hs : 0 < s)
    (t₀ : EuclideanSpace ℝ (Fin 3)) (g : E4 → I.AH.Y) (hg : ContMDiff 𝓘₄ 𝓘₄ ∞ g)
    (hr : ∀ w, I.P.gs * I.AH.r (g w) < I.P.r1) (p : E7) :
    s⁻¹ ^ 3 • chartReading (coRA_chart I d n s t₀ g) (phiProd I.P I.AH) p =
      (elemForm ![1, 2, 3] : Alt 3) + (I.P.gs / s) ^ 2 •
        ((ContinuousAlternatingMap.wedge (tfm 1) (zTerm I.AH g 0 p) +
          ContinuousAlternatingMap.wedge (tfm 2) (zTerm I.AH g 1 p)) +
          ContinuousAlternatingMap.wedge (tfm 3) (zTerm I.AH g 2 p)) +
      (-((I.P.gs / s) ^ 2 * (s * I.P.LT / (I.P.L2 * I.P.L3) * E7.coord 2 p +
          s * I.P.LT / (I.P.L2 * I.P.L3) * t₀ 1))) •
        ContinuousAlternatingMap.wedge (tfm 3) (zTerm I.AH g 0 p) := by
  have hΦ := (w2_chart_smooth I d n s t₀ g hg hr) p
  rw [reading_val_phiProd _ _ _ p (hΦ.mdifferentiableAt (by simp))]
  have hfun : (fun v ↦ (coRA_chart I d n s t₀ g v).1) =
      rawChart I.AH (nMul n (nScale I.P s t₀)) (chartT I.P n s) g := funext (w2_chart_val I d n s t₀ g hr)
  rw [hfun]
  have hsh := reading_phiProdX_shift I.P I.AH n (nMul n (nScale I.P s t₀)) (s * t₀ 1 / I.P.L2) (w2_a1 I.P n s t₀) g hs
    (hg (wProj p)) (p := p)
  rw [hsh, A1_eq_zero, A0_eq_elem]
  have hT := I.P.LT_pos.ne'
  have h2 := I.P.L2_pos.ne'
  have h3 := I.P.L3_pos.ne'
  have he : I.P.LT * (s * t₀ 1 / I.P.L2) / I.P.L3 = s * I.P.LT / (I.P.L2 * I.P.L3) * t₀ 1 := by
    field_simp
  rw [he]
  simp only [smul_zero, add_zero]
  set c := s * I.P.LT / (I.P.L2 * I.P.L3)
  simp only [smul_add, smul_smul, ContinuousAlternatingMap.wedge_smul_left]
  module

/-- The reading of the model, as the product form. -/
theorem w2_coreReading {AH : AtiyahHitchinData} (m : CoreModel AH) (y : AH.Y) (p : E7) :
    coreReading m y p = (elemForm ![1, 2, 3] : Alt 3) + m.κ ^ 2 •
      ((ContinuousAlternatingMap.wedge (tfm 1) (zTerm AH (m.chartY y) 0 p) +
        ContinuousAlternatingMap.wedge (tfm 2) (zTerm AH (m.chartY y) 1 p)) +
        ContinuousAlternatingMap.wedge (tfm 3) (zTerm AH (m.chartY y) 2 p)) := by
  unfold coreReading
  simp only [Fin.sum_univ_three, smul_add]
  have e1 : (elemForm (k := 1) ![![1, 2, 3] 0] : Alt 1) = tfm 1 := (tfm_eq_e1s 1).symm
  have e2 : (elemForm (k := 1) ![![1, 2, 3] 1] : Alt 1) = tfm 2 := (tfm_eq_e1s 2).symm
  have e3 : (elemForm (k := 1) ![![1, 2, 3] 2] : Alt 1) = tfm 3 := (tfm_eq_e1s 3).symm
  rw [e1, e2, e3]
  rfl

/-- **Exact difference** (as a function of `p`). -/
theorem w2_diff (I : ConstructionInput) (d : CoreCover I.P I.AH) (n : E3) {s : ℝ} (hs : 0 < s)
    (t₀ : EuclideanSpace ℝ (Fin 3)) (g : E4 → I.AH.Y) (hg : ContMDiff 𝓘₄ 𝓘₄ ∞ g)
    (hr : ∀ w, I.P.gs * I.AH.r (g w) < I.P.r1) {AH' : AtiyahHitchinData} (m : CoreModel AH') (y : AH'.Y) (h : I.AH = AH')
    (hm : m.κ = I.P.gs / s) (hgm : g = fun w ↦ ycast h.symm (m.chartY y w)) (p : E7) :
    s⁻¹ ^ 3 • chartReading (coRA_chart I d n s t₀ g) (phiProd I.P I.AH) p - coreReading m y p =
      (-((I.P.gs / s) ^ 2 * (s * I.P.LT / (I.P.L2 * I.P.L3)) * E7.coord 2 p +
          (I.P.gs / s) ^ 2 * (s * I.P.LT / (I.P.L2 * I.P.L3)) * t₀ 1)) •
        ContinuousAlternatingMap.wedge (tfm 3) (zTerm AH' (m.chartY y) 0 p) := by
  rw [w2_reading_core I d n hs t₀ g hg hr p, w2_coreReading, hm]
  have hz : ∀ j, zTerm I.AH g j p = zTerm AH' (m.chartY y) j p := fun j ↦ by
    rw [hgm]; exact zTerm_cast h (m.chartY y) j p
  rw [hz 0, hz 1, hz 2]
  module


theorem w2_const_le (P : Params) {s : ℝ} (hs : P.gs ≤ s) :
    (P.gs / s) ^ 2 * (s * P.LT / (P.L2 * P.L3)) ≤ Scales.ε P / 16 := by
  have hg := P.gs_pos
  have hT := P.LT_pos
  have h2 := P.L2_pos
  have h3 := P.L3_pos
  have hs0 : 0 < s := lt_of_lt_of_le hg hs
  have hgs1 : P.gs / s ≤ 1 := (div_le_one hs0).2 hs
  have h16 : 16 * P.LT ^ 2 ≤ P.L2 * P.L3 := by
    nlinarith [P.L2_ge, P.L3_ge]
  have e : (P.gs / s) ^ 2 * (s * P.LT / (P.L2 * P.L3)) = P.gs * (P.gs / s) * (P.LT / (P.L2 * P.L3)) := by
    field_simp
  rw [e]
  have h4 : P.LT / (P.L2 * P.L3) ≤ 1 / (16 * P.LT) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h5 : P.gs * (P.gs / s) * (P.LT / (P.L2 * P.L3)) ≤ P.gs * 1 * (1 / (16 * P.LT)) := by
    gcongr
  refine h5.trans (le_of_eq ?_)
  unfold Scales.ε
  field_simp

/-- **CR-5.** -/
theorem coRA_prod_reading_W2 (hI : FamilyScales Is) (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) (Cy : ℝ) :
    ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ (Sf : SolFamily Is) (chartY : Yc.ah.Y → E4 → Yc.ah.Y) (hc : GoodChartY Yc.ah Cy chartY)
      (k : ℕ) (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH),
      (Is (k + Sf.N₀)).P.gs ≤ (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) →
      ∀ R, 1 ≤ coK hI Sf k F q * R →
      (Is (k + Sf.N₀)).P.gs * (R + 1) < Scales.rc (Is (k + Sf.N₀)).P →
      (Is (k + Sf.N₀)).P.gs * (R + 1) < (Is (k + Sf.N₀)).P.r1 →
      ∀ t₀ : EuclideanSpace ℝ (Fin 3), ‖t₀‖ ≤ R → ∀ y : Yc.ah.Y, Yc.ah.r y ≤ R →
        ContDiffOn ℝ 1 (fun p ↦ ((Sf.datum hI k).ρ (Sf.coreMapD hI k F q))⁻¹ ^ 3 •
            chartReading (coRA_chart (Is (k + Sf.N₀)) q q.1.1 ((Sf.datum hI k).ρ (Sf.coreMapD hI k F q)) t₀
              (fun w ↦ ycast (hY (k + Sf.N₀)).symm (chartY y w))) (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p -
            coreReading (coMH hI Sf Yc k F q chartY hc) y p) (ball 0 (1 / 2)) ∧
        holderENormOn 1 α₀ (ball 0 (1 / 2)) (fun p ↦ ((Sf.datum hI k).ρ (Sf.coreMapD hI k F q))⁻¹ ^ 3 •
            chartReading (coRA_chart (Is (k + Sf.N₀)) q q.1.1 ((Sf.datum hI k).ρ (Sf.coreMapD hI k F q)) t₀
              (fun w ↦ ycast (hY (k + Sf.N₀)).symm (chartY y w))) (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p -
            coreReading (coMH hI Sf Yc k F q chartY hc) y p) ≤
          ENNReal.ofReal (Cg * (Scales.ε (Is (k + Sf.N₀)).P * (R + 1))) := by
  obtain ⟨BX, hBX0, hBX⟩ := lawTerm_jb Cy
  refine ⟨2 * BX, by positivity, ?_⟩
  intro Sf chartY hc k F q hs R hκR _hrc hr1 t₀ ht₀ y hy
  set s := (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) with hs_def
  have hg0 : 0 < (Is (k + Sf.N₀)).P.gs := (Is (k + Sf.N₀)).P.gs_pos
  have hs0 : 0 < s := lt_of_lt_of_le hg0 hs
  have hκ : coK hI Sf k F q = (Is (k + Sf.N₀)).P.gs / s := rfl
  have hκ0 : 0 < coK hI Sf k F q := by rw [hκ]; positivity
  have hκ1 : coK hI Sf k F q ≤ 1 := by rw [hκ]; exact (div_le_one hs0).2 hs
  have hR0 : 0 ≤ R := by
    by_contra hneg
    push Not at hneg
    nlinarith
  have hm : (coMH hI Sf Yc k F q chartY hc).κ = (Is (k + Sf.N₀)).P.gs / s := by
    unfold coMH
    rw [coreMdl_κ Yc.ah chartY hc hκ0 hκ1, hκ]
  set g : E4 → (Is (k + Sf.N₀)).AH.Y := fun w ↦ ycast (hY (k + Sf.N₀)).symm (chartY y w) with hg_def
  have hgsm : ContMDiff 𝓘₄ 𝓘₄ ∞ g := ycast_comp_smooth (hY (k + Sf.N₀)) (hc.1 y)
  have hrg : ∀ w, (Is (k + Sf.N₀)).P.gs * (Is (k + Sf.N₀)).AH.r (g w) < (Is (k + Sf.N₀)).P.r1 := by
    intro w
    have h1 : (Is (k + Sf.N₀)).AH.r (g w) = Yc.ah.r (chartY y w) := ycast_r' (hY (k + Sf.N₀)) _
    have h2 := hc.2.2.2.2.1 y w
    have h3 : Yc.ah.r (chartY y w) ≤ R + 1 := by
      have := (abs_le.1 h2).2
      linarith
    calc (Is (k + Sf.N₀)).P.gs * (Is (k + Sf.N₀)).AH.r (g w) ≤ (Is (k + Sf.N₀)).P.gs * (R + 1) := by rw [h1]; gcongr
      _ < (Is (k + Sf.N₀)).P.r1 := hr1
  have hdiff := fun p ↦ w2_diff (Is (k + Sf.N₀)) q q.1.1 hs0 t₀ g hgsm hrg (coMH hI Sf Yc k F q chartY hc) y (hY (k + Sf.N₀)) hm rfl p
  set c' := ((Is (k + Sf.N₀)).P.gs / s) ^ 2 * (s * (Is (k + Sf.N₀)).P.LT / ((Is (k + Sf.N₀)).P.L2 * (Is (k + Sf.N₀)).P.L3)) with hc'
  have hLT := (Is (k + Sf.N₀)).P.LT_pos
  have hL2 := (Is (k + Sf.N₀)).P.L2_pos
  have hL3 := (Is (k + Sf.N₀)).P.L3_pos
  have hc'0 : 0 ≤ c' := by positivity
  have hc'le : c' ≤ Scales.ε (Is (k + Sf.N₀)).P / 16 := w2_const_le (Is (k + Sf.N₀)).P hs
  have hε0 : 0 ≤ Scales.ε (Is (k + Sf.N₀)).P := by unfold Scales.ε; exact div_nonneg hg0.le (Is (k + Sf.N₀)).P.LT_pos.le
  have ht1 : |t₀ 1| ≤ R := (by
    have : ‖t₀ 1‖ ≤ ‖t₀‖ := PiLp.norm_apply_le t₀ 1
    rw [Real.norm_eq_abs] at this
    linarith)
  set Bk := Scales.ε (Is (k + Sf.N₀)).P / 16 * (R + 1) with hBk
  have hBkle : c' * (1 + |t₀ 1|) ≤ Bk := by
    calc c' * (1 + |t₀ 1|) ≤ Scales.ε (Is (k + Sf.N₀)).P / 16 * (R + 1) := by
          apply mul_le_mul hc'le (by linarith) (by positivity) (by positivity)
      _ = Bk := rfl
  obtain ⟨hcd, hjb⟩ := hBX Yc.ah chartY hc y c' (t₀ 1) Bk hBkle hc'0
  have hfun : (fun p ↦ s⁻¹ ^ 3 • chartReading (coRA_chart (Is (k + Sf.N₀)) q q.1.1 s t₀ g) (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p -
        coreReading (coMH hI Sf Yc k F q chartY hc) y p) =
      fun p : E7 ↦ (-(c' * E7.coord 2 p + c' * t₀ 1)) •
        ContinuousAlternatingMap.wedge (tfm 3) (zTerm Yc.ah (chartY y) 0 p) := by
    funext p
    exact hdiff p
  rw [hfun]
  refine ⟨hcd.contDiffOn.of_le (by exact_mod_cast le_top), ?_⟩
  refine (lawTerm_holder hcd hjb).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [hBk]
  nlinarith [mul_nonneg hε0 (by linarith : (0 : ℝ) ≤ R + 1), hBX0]

end CoreReadingW2
end Approx
end EinsteinSmallDiameter
