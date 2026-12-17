import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighReadingAuxC10
import EinsteinSmallDiameter.Approx.AtlasModelsBulkLowGenAAux1

/-!
# `HiGen` twins of the reading lemmas, part 1: geometry, margins, `loV_reading'`, `loIV_reading'`

Copy of `AtlasModelsBulkHighReadingAuxC6/7/8` with the region hypothesis `s > √(L_T L_b)` replaced by `HiGen τ Rm`.
What changes: (i) the chart margin is `s/(4 Rm)` (not `s/(4 hiRX)`): `hiG_geom`, `hiG_mar_V`, `hiG_mar_IV` (the only places
where `HiGen` is used: `L_T ≤ s/(2Rm)`, `4Rm R_P < s`); (ii) the power budget `hiC_num` is applied with `R = 2Rm ≤ 2 hiRX`,
so the error is `C hiErr`, independent of `τ`; `hiC_num_member` is not needed. The lemmas ask for `C (hiErr + τ) ≤ ε`, which
implies `C hiErr ≤ ε` (`τ > 0`, `C ≥ 0`). No extra hypothesis beyond `HiGen` is needed (`2τ Rm ≤ 1` is used; `4τ Rm ≤ 1` is not).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Set Filter Topology Bundle Manifold Metric

set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 3

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models Curv RminLip BulkTorsion ChartNorm

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

/-- The geometry of the chart balls under `HiGen`: `c = s/(4Rm)` exceeds `R_P`, `4R_P`, `L_T/4`, `L_T/64`. -/
theorem hiG_geom (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D)
    {τ Rm : ℝ} (hg : HiGen hI Sf k p₀ τ Rm) (hR : 0 < Rm) :
    (Is (k + Sf.N₀)).P.R < hiS hI Sf k p₀ / (4 * Rm) ∧
    4 * (Is (k + Sf.N₀)).P.R ≤ hiS hI Sf k p₀ / (4 * Rm) ∧
    (Is (k + Sf.N₀)).P.LT / 4 ≤ hiS hI Sf k p₀ / (4 * Rm) ∧
    (Is (k + Sf.N₀)).P.LT / 64 ≤ hiS hI Sf k p₀ / (4 * Rm) := by
  have hs0 := whn_s_pos hI Sf k p₀
  have hτ := lg_tau_pos hI Sf k p₀ hg
  have h16 := (Is (k + Sf.N₀)).P.R_lt_LT
  have hRP := (Is (k + Sf.N₀)).P.R_pos
  have hT := (Is (k + Sf.N₀)).P.LT_pos
  have h1 := hg.1
  have h3 := hg.2.2
  have hXL : Rm * (Is (k + Sf.N₀)).P.LT ≤ hiS hI Sf k p₀ / 2 := by
    calc Rm * (Is (k + Sf.N₀)).P.LT ≤ Rm * (τ * hiS hI Sf k p₀) := by gcongr
      _ = (τ * Rm) * hiS hI Sf k p₀ := by ring
      _ ≤ (1 / 2) * hiS hI Sf k p₀ := by gcongr; linarith
      _ = _ := by ring
  have h7 : (Is (k + Sf.N₀)).P.LT / 4 ≤ hiS hI Sf k p₀ / (4 * Rm) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have h4 : 4 * (Is (k + Sf.N₀)).P.R ≤ hiS hI Sf k p₀ / (4 * Rm) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  refine ⟨by linarith, h4, h7, by linarith⟩

theorem hiG_mar_V (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D) {R : ℝ}
    (hR : 0 < R) (v : E7) (hv : v ∈ (hiMV hI Sf k p₀).Adm R) :
    ∀ y : E7, ‖y‖ ≤ 3 / 2 * (hiMV hI Sf k p₀).rad v →
      1 / (4 * R) ≤ infDist (v + y) (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) := by
  intro y hy
  have hq := msm_quarter (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) v y hy
  have hd : 1 / R ≤ infDist v (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) := hv.2
  have e : 1 / (4 * R) = (1 / R) / 4 := by field_simp
  rw [e]; linarith

theorem hiG_mar_IV (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D)
    (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hne : (hiCl hI Sf k p₀ t).Nonempty) {R : ℝ}
    (hR : 1 ≤ min R (modelS t)) (v : E7)
    (hv : v ∈ (hiMIV hI Sf k p₀ t hne).Adm (min R (modelS t))) :
    ∀ y : E7, ‖y‖ ≤ 3 / 2 * (hiMIV hI Sf k p₀ t hne).rad v →
      1 / (4 * min R (modelS t)) ≤ infDist (v + y) (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) := by
  intro y hy
  have hX0 : 0 < min R (modelS t) := by linarith
  have hLcl : (hiMIV hI Sf k p₀ t hne).L = ⋃ Q ∈ mdlLcl (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀)
      (hiS hI Sf k p₀) (hiW t), (Q : Set E7) := rfl
  have hradeq : (hiMIV hI Sf k p₀ t hne).rad v = min 1 (infDist v (⋃ Q ∈ mdlLcl (Is (k + Sf.N₀)).P
      (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) (hiW t), (Q : Set E7)) / 2) := rfl
  rw [hradeq] at hy
  have hq := msm_quarter _ v y hy
  have hd : 1 / min R (modelS t) ≤ infDist v (⋃ Q ∈ mdlLcl (Is (k + Sf.N₀)).P
      (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) (hiW t), (Q : Set E7)) := by
    have h1 : 1 / min R (modelS t) ≤ infDist v (hiMIV hI Sf k p₀ t hne).L := hv.2
    rw [hLcl] at h1
    exact h1
  have hnorm : ‖v‖ ≤ modelS t := hv.1.trans (min_le_right _ _)
  have hy1 : ‖y‖ ≤ 3 / 2 := hy.trans (by
    have : min 1 (infDist v (⋃ Q ∈ mdlLcl (Is (k + Sf.N₀)).P
      (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) (hiW t), (Q : Set E7)) / 2) ≤ 1 := min_le_left _ _
    linarith)
  have hall := msm_infDist_all (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) (hiW t) (v + y)
  have hS2 := whl_modelS_ge t ht
  have hW : 1 ≤ hiW t - ‖v + y‖ := by
    have := norm_add_le v y
    unfold hiW; linarith
  have h4 : 1 / (4 * min R (modelS t)) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have hcl : 1 / (4 * min R (modelS t)) ≤ infDist (v + y) (⋃ Q ∈ mdlLcl (Is (k + Sf.N₀)).P
      (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) (hiW t), (Q : Set E7)) := by
    have e : 1 / (4 * min R (modelS t)) = (1 / min R (modelS t)) / 4 := by field_simp
    rw [e]; linarith
  exact le_trans (le_min hcl (h4.trans hW)) hall

set_option maxHeartbeats 1600000 in
theorem hiG_phi_main (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (N₁ : ℕ) (Cr : ℝ), 0 ≤ Cr ∧ ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      ∀ (τ : ℝ) (m : FlatModel) (Rm : ℝ), 1 ≤ Rm → Rm ≤ hiRX Sf k → HiGen hI Sf k p₀ τ Rm → ∀ v ∈ m.Adm Rm,
      (∀ y : E7, ‖y‖ ≤ 3 / 2 * m.rad v → 1 / (4 * Rm) ≤
        infDist (v + y) (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀))) →
      holderENormOn 1 α₀ (ball v (m.rad v))
        (fun p ↦ (hiS hI Sf k p₀)⁻¹ ^ 3 • chartReading (hiPsi hI Sf k p₀ m Rm v) (Sf.datum hI k).φ p - stdPhi) ≤
        ENNReal.ofReal (Cr * hiErr Sf k) := by
  obtain ⟨K, K₂, N₀, hK, hK₂, hphi⟩ := hiC_phi_close hI hF
  obtain ⟨Nn, hnum⟩ := hiC_num hI K₂ hK₂
  refine ⟨max ⌈N₀⌉₊ Nn, 144 * K, by positivity, fun Sf hN k p₀ τ m Rm hRm1 hRX hg v hv hmarg => ?_⟩
  have hN0 : ⌈N₀⌉₊ ≤ Sf.N₀ := (le_max_left _ _).trans hN
  have hNn : Nn ≤ Sf.N₀ := (le_max_right _ _).trans hN
  have hR' : 0 < Rm := by linarith
  have hNreal : N₀ ≤ ((k + Sf.N₀ : ℕ) : ℝ) := by
    have h1 := Nat.le_ceil N₀
    have h2 : (⌈N₀⌉₊ : ℝ) ≤ ((k + Sf.N₀ : ℕ) : ℝ) := by
      exact_mod_cast hN0.trans (Nat.le_add_left _ k)
    linarith
  have hX0 : 0 < Rm := hR'
  have hs0 := whn_s_pos hI Sf k p₀
  have hsLb := whn_s_le_Lb hI Sf k p₀
  obtain ⟨hc1, hc4, hc7, hc64⟩ := hiG_geom hI Sf k p₀ hg hR'
  have hdpos : 0 < infDist v m.L := lt_of_lt_of_le (one_div_pos.2 hR') hv.2
  have hrad : 0 < m.rad v := by unfold FlatModel.rad; exact lt_min one_pos (by linarith)
  have hrad1 : m.rad v ≤ 1 := min_le_left _ _
  set c := hiS hI Sf k p₀ / (4 * Rm) with hcdef
  have hmarc : ∀ y : E7, ‖y‖ ≤ 3 / 2 * m.rad v → c ≤ hiS hI Sf k p₀ * infDist (v + y)
      (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) := by
    intro y hy
    have := hmarg y hy
    calc c = hiS hI Sf k p₀ * (1 / (4 * Rm)) := by rw [hcdef]; ring
      _ ≤ _ := by gcongr
  have hpkg := hiC_chart_pkg (Is (k + Sf.N₀)) p₀ hs0 v (r := m.rad v) hc1 (fun y hy t ht => by
    refine hmarc _ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    calc t * ‖y‖ ≤ 1 * ‖y‖ := by gcongr; exact ht.2
      _ ≤ 3 / 2 * m.rad v := by linarith)
  obtain ⟨hdom, hΦM, hG, hrmin⟩ := hpkg
  have hΦsm := hiC_Phiv_smooth (Is (k + Sf.N₀)) p₀ hs0 v hrad hc1 hmarc
  have hrmq : ∀ q ∈ ball (0 : E7) (m.rad v), c ≤ rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3
      (Is (k + Sf.N₀)).P.LT (toE6.symm (abxBase (Is (k + Sf.N₀)).P (hiS hI Sf k p₀)
        (toE6 (bulkProj (Is (k + Sf.N₀)).D (mdlCentre (Is (k + Sf.N₀)) p₀ (hiS hI Sf k p₀) v))) q)) := by
    intro q hq
    exact (hmarc q (by have := mem_ball_zero_iff.1 hq; linarith)).trans (hrmin q hq)
  obtain ⟨hmρ, hB, hK2⟩ := hnum Sf hNn k (hiS hI Sf k p₀) (2 * Rm) hs0 hsLb (by linarith) (by linarith)
  have hvr : ∀ q ∈ ball (0 : E7) (m.rad v), hiS hI Sf k p₀ / (2 * (2 * Rm)) ≤ varrho (Is (k + Sf.N₀)).P
      (toE6.symm (abxBase (Is (k + Sf.N₀)).P (hiS hI Sf k p₀)
        (toE6 (bulkProj (Is (k + Sf.N₀)).D (mdlCentre (Is (k + Sf.N₀)) p₀ (hiS hI Sf k p₀) v))) q)) := by
    intro q hq
    have e : hiS hI Sf k p₀ / (2 * (2 * Rm)) = c := by rw [hcdef]; ring
    rw [e]
    refine le_min (hrmq q hq) ?_
    have : c ≤ hiS hI Sf k p₀ := by
      rw [hcdef, div_le_iff₀ (by positivity)]; nlinarith [hs0]
    exact this.trans hsLb
  obtain ⟨hcd, f0, f1, f2⟩ := hphi (k + Sf.N₀) hNreal (hiS hI Sf k p₀) hs0 hmρ (2 * Rm) (by linarith)
    (mdlCentre (Is (k + Sf.N₀)) p₀ (hiS hI Sf k p₀) v) hrad hrad1 hΦM hdom hG
    (fun q hq => hc64.trans (hrmq q hq)) hvr hK2
  set b : ℝ := 36 * K * hiErr Sf k with hb
  have hb0 : 0 ≤ b := by have := hiErr_nonneg Sf k; positivity
  have hKb : K * ((2 * Rm) ^ 3 * (Scales.mt (Is (k + Sf.N₀)).P * hiS hI Sf k p₀ +
      Scales.ε (Is (k + Sf.N₀)).P * Real.log (1 / Scales.ε (Is (k + Sf.N₀)).P) * (2 * Rm))) ≤ b := by
    calc _ ≤ K * (36 * hiErr Sf k) := mul_le_mul_of_nonneg_left hB hK
      _ = b := by rw [hb]; ring
  have hshift := hiC_holder_shift (v := v) hrad1 hcd hb0 (fun x hx => (f0 x hx).trans hKb)
    (fun x hx => (f1 x hx).trans hKb) (fun x hx => (f2 x hx).trans hKb)
  have hfar : ∀ q ∈ ball (0 : E7) (m.rad v), 2 * Scales.rc (Is (k + Sf.N₀)).P ≤
      rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
        (bulkProj (Is (k + Sf.N₀)).D (hiPhi0 hI Sf k p₀ v q)) := by
    intro q hq
    have h1 := hrmq q hq
    have h2 := hG q hq
    have e : toE6.symm (abxBase (Is (k + Sf.N₀)).P (hiS hI Sf k p₀)
        (toE6 (bulkProj (Is (k + Sf.N₀)).D (mdlCentre (Is (k + Sf.N₀)) p₀ (hiS hI Sf k p₀) v))) q) =
        bulkProj (Is (k + Sf.N₀)).D (hiPhi0 hI Sf k p₀ v q) := by
      rw [← h2, Equiv.symm_apply_apply]
    rw [e] at h1
    have h8 : Scales.rc (Is (k + Sf.N₀)).P = (Is (k + Sf.N₀)).P.LT / 8 := rfl
    rw [h8]; linarith
  have hcongr : ∀ p ∈ ball v (m.rad v),
      (hiS hI Sf k p₀)⁻¹ ^ 3 • chartReading (hiPsi hI Sf k p₀ m Rm v) (Sf.datum hI k).φ p - stdPhi =
      (fun q => (hiS hI Sf k p₀)⁻¹ ^ 3 • chartReading (hiPhi0 hI Sf k p₀ v) (phiAdd (Is (k + Sf.N₀))) q - stdPhi) (p - v) := by
    intro p hp
    simp only []
    rw [hiC_read_phi hI Sf k p₀ m Rm v hv hΦsm hΦM hrad hfar p hp]
  rw [holderENormOn_congr_open 1 α₀ isOpen_ball hcongr]
  refine hshift.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [hb]; ring


/-- `loV_reading`. -/
theorem loV_reading' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cr : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ τ : ℝ, HiGen hI Sf k p₀ τ R →
      ∀ ε : ℝ, Cr * (hiErr Sf k + τ) ≤ ε →
        ∀ v ∈ (hiMV hI Sf k p₀).Adm R, holderENormOn 1 α₀ (ball v ((hiMV hI Sf k p₀).rad v))
          (fun p ↦ ((Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀))⁻¹ ^ 3 • chartReading ((hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) v) (Sf.datum hI k).φ p - stdPhi) ≤ ENNReal.ofReal ε := by
  obtain ⟨N₁, Cr, hCr, h⟩ := hiG_phi_main hI hF
  refine ⟨N₁, Cr, fun Sf hT k p₀ R hRlo hRhi τ hτ ε hε v hv => ?_⟩
  have hR1 : 1 ≤ R := by linarith [four_lt_modelRlo Yc.ah]
  have hR : 0 < R := by linarith
  have hτ0 := lg_tau_pos hI Sf k p₀ hτ
  have hCt : Cr * hiErr Sf k ≤ ε := by nlinarith [mul_nonneg hCr hτ0.le]
  exact (h Sf hT.2.2.2 k p₀ τ (hiMV hI Sf k p₀) R hR1 hRhi hτ v hv
    (hiG_mar_V hI Sf k p₀ hR v hv)).trans (ENNReal.ofReal_le_ofReal hCt)

/-- `loIV_reading`. -/
theorem loIV_reading' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cr : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t →
      ∀ hne : (hiCl hI Sf k p₀ t).Nonempty, ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ τ : ℝ, HiGen hI Sf k p₀ τ (min R (modelS t)) →
      ∀ ε : ℝ, Cr * (hiErr Sf k + τ) ≤ ε →
        ∀ v ∈ (hiMIV hI Sf k p₀ t hne).Adm (min R (modelS t)), holderENormOn 1 α₀ (ball v ((hiMIV hI Sf k p₀ t hne).rad v))
          (fun p ↦ ((Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀))⁻¹ ^ 3 • chartReading ((hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) v) (Sf.datum hI k).φ p - stdPhi) ≤ ENNReal.ofReal ε := by
  obtain ⟨N₁, Cr, hCr, h⟩ := hiG_phi_main hI hF
  refine ⟨N₁, Cr, fun Sf hT k p₀ t ht hc hne R hRlo hRhi τ hτ ε hε v hv => ?_⟩
  have hR4 : 4 < R := (four_lt_modelRlo Yc.ah).trans_le hRlo
  have hS2 := whl_modelS_ge t ht
  have hRm : 1 ≤ min R (modelS t) := le_min (by linarith) (by linarith)
  have hτ0 := lg_tau_pos hI Sf k p₀ hτ
  have hCt : Cr * hiErr Sf k ≤ ε := by nlinarith [mul_nonneg hCr hτ0.le]
  exact (h Sf hT.2.2.2 k p₀ τ (hiMIV hI Sf k p₀ t hne) (min R (modelS t)) hRm ((min_le_left _ _).trans hRhi) hτ v hv
    (hiG_mar_IV hI Sf k p₀ t ht hne hRm v hv)).trans (ENNReal.ofReal_le_ofReal hCt)

end Approx
end EinsteinSmallDiameter
