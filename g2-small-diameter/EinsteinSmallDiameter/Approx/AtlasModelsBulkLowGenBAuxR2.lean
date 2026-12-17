import EinsteinSmallDiameter.Approx.AtlasModelsBulkLowGenBAuxR1

/-! # `loV_kernel'`: copy of `hiC_kern_main` with `HiGen`. -/


open scoped ContDiff Manifold NNReal ENNReal Topology
open Set Filter Topology Bundle Manifold Metric

set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 3

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models Curv RminLip BulkTorsion ChartNorm Construction.AHEndModel

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}


set_option maxHeartbeats 1600000 in
theorem hiG_kern_main (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (N₁ : ℕ) (Cr : ℝ), 0 ≤ Cr ∧ ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      ∀ (τ : ℝ) (m : FlatModel) (Rm : ℝ), 1 ≤ Rm → Rm ≤ hiRX Sf k → HiGen hI Sf k p₀ τ Rm → ∀ v ∈ m.Adm Rm,
      (∀ y : E7, ‖y‖ ≤ 3 / 2 * m.rad v → 1 / (4 * Rm) ≤
        infDist (v + y) (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀))) →
      ∀ (κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3), KernelSpec hI Sf κ → ∀ a : Fin 7,
      holderENormOn 1 0 (ball v (m.rad v))
        (fun p ↦ (hiS hI Sf k p₀)⁻¹ ^ 3 • chartReading (hiPsi hI Sf k p₀ m Rm v) (κ k a) p - kbStd a) ≤
        ENNReal.ofReal (Cr * hiErr Sf k) := by
  obtain ⟨K, K₂, N₀, hK, hK₂, hphi⟩ := hiC_kern_close hI hF
  obtain ⟨Nn, hnum⟩ := hiC_num hI K₂ hK₂
  refine ⟨max ⌈N₀⌉₊ Nn, 144 * K, by positivity, fun Sf hN k p₀ τ m Rm hRm1 hRX hg v hv hmarg κ hκ a => ?_⟩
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
  obtain ⟨hcd, f0, f1, f2⟩ := (hphi (k + Sf.N₀) hNreal (hiS hI Sf k p₀) hs0 hmρ (2 * Rm) (by linarith)
    (mdlCentre (Is (k + Sf.N₀)) p₀ (hiS hI Sf k p₀) v) hrad hrad1 hΦM hdom hG
    (fun q hq => hc64.trans (hrmq q hq)) hvr hK2) a
  set b : ℝ := 36 * K * hiErr Sf k with hb
  have hb0 : 0 ≤ b := by have := hiErr_nonneg Sf k; positivity
  have hKb : K * ((2 * Rm) ^ 3 * (Scales.mt (Is (k + Sf.N₀)).P * hiS hI Sf k p₀ +
      Scales.ε (Is (k + Sf.N₀)).P * Real.log (1 / Scales.ε (Is (k + Sf.N₀)).P) * (2 * Rm))) ≤ b := by
    calc _ ≤ K * (36 * hiErr Sf k) := mul_le_mul_of_nonneg_left hB hK
      _ = b := by rw [hb]; ring
  have hshift := hiC_holder_shift_zero (v := v) hb0 (fun x hx => (f0 x hx).trans hKb)
    (fun x hx => (f1 x hx).trans hKb)
  have hcut : ∀ q ∈ ball (0 : E7) (m.rad v), 4 * (Is (k + Sf.N₀)).P.R ≤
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
    linarith
  have hcongr : ∀ p ∈ ball v (m.rad v),
      (hiS hI Sf k p₀)⁻¹ ^ 3 • chartReading (hiPsi hI Sf k p₀ m Rm v) (κ k a) p - kbStd a =
      (fun q => (hiS hI Sf k p₀)⁻¹ ^ 3 • (kForm (Is (k + Sf.N₀)) a (hiPhi0 hI Sf k p₀ v q)).compContinuousLinearMap (dPhi (hiPhi0 hI Sf k p₀ v) q) - kbStd a) (p - v) := by
    intro p hp
    simp only []
    rw [hiC_read_kern hI Sf k p₀ m Rm v hv κ hκ a hΦsm hΦM hrad hcut p hp]
  rw [holderENormOn_congr_open 1 0 isOpen_ball hcongr]
  refine hshift.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [hb]; ring

/-- `loV_kernel`. -/
theorem loV_kernel' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Ck : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ τ : ℝ, HiGen hI Sf k p₀ τ R →
      ∀ ε : ℝ, Ck * (hiErr Sf k + τ) ≤ ε →
        ∀ κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3, KernelSpec hI Sf κ →
        ∀ v ∈ (hiMV hI Sf k p₀).Adm R, ∀ a, holderENormOn 1 0 (ball v ((hiMV hI Sf k p₀).rad v))
          (fun p ↦ ((Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀))⁻¹ ^ 3 • chartReading ((hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) v) (κ k a) p - kbStd a) ≤ ENNReal.ofReal ε := by
  obtain ⟨N₁, Cr, hCr, h⟩ := hiG_kern_main hI hF
  refine ⟨N₁, Cr, fun Sf hT k p₀ R hRlo hRhi τ hτ ε hε κ hκ v hv a => ?_⟩
  have hR1 : 1 ≤ R := by linarith [four_lt_modelRlo Yc.ah]
  have hR : 0 < R := by linarith
  have hτ0 := lg_tau_pos hI Sf k p₀ hτ
  have hCt : Cr * hiErr Sf k ≤ ε := by nlinarith [mul_nonneg hCr hτ0.le]
  exact (h Sf hT.2.2.2 k p₀ τ (hiMV hI Sf k p₀) R hR1 hRhi hτ v hv
    (hiG_mar_V hI Sf k p₀ hR v hv) κ hκ a).trans (ENNReal.ofReal_le_ofReal hCt)

end Approx
end EinsteinSmallDiameter
