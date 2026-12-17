import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighReadingAuxC6

/-!
# Reading lemmas, L7 part 3: the model-independent core of the three lemmas

`hiC_phi_main`: for every flat model `m`, `R' > 0` and admissible `v` whose chart margin `1/(4 hiRX) ≤ dist(v + y, L_all)`
(`‖y‖ ≤ 3/2 rad v`) holds, `‖s⁻³Ψ_v^*φ − φ₀‖_{C^{1,α₀}(B(v, rad v))} ≤ Cr·hiErr`.
`hiC_kern_main`: the same for `κ_a` and `kbStd a` in `C^{1,0}`.
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Set Filter Topology Bundle Manifold Metric

set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 3

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models Curv RminLip BulkTorsion ChartNorm

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

/-- `√(L_T L_b) = X⁸ L_T` for `X = hiRX`. -/
theorem hiC_sqrt_eq (Sf : SolFamily Is) (k : ℕ) :
    Real.sqrt ((Is (k + Sf.N₀)).P.LT * Scales.Lb (Is (k + Sf.N₀)).P) = hiRX Sf k ^ 8 * (Is (k + Sf.N₀)).P.LT := by
  have hT := (Is (k + Sf.N₀)).P.LT_pos
  have h16 := whn_X16 Sf k
  have hX0 : 0 ≤ hiRX Sf k := Real.rpow_nonneg (inv_nonneg.2 (div_nonneg hT.le (Real.sqrt_nonneg _))) _
  have : (Is (k + Sf.N₀)).P.LT * Scales.Lb (Is (k + Sf.N₀)).P = (hiRX Sf k ^ 8 * (Is (k + Sf.N₀)).P.LT) ^ 2 := by
    have : Scales.Lb (Is (k + Sf.N₀)).P = hiRX Sf k ^ 16 * (Is (k + Sf.N₀)).P.LT := by
      rw [h16]; field_simp
    rw [this]; ring
  rw [this]
  exact Real.sqrt_sq (by positivity)

/-- The geometry shared by all chart balls of the upper-bulk models. -/
theorem hiC_geom (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D)
    (hreg : Real.sqrt ((Is (k + Sf.N₀)).P.LT * Scales.Lb (Is (k + Sf.N₀)).P) < hiS hI Sf k p₀)
    (hX2 : 2 ≤ hiRX Sf k) (hnum : 16 * hiRX Sf k * (Is (k + Sf.N₀)).P.R <
      Real.sqrt ((Is (k + Sf.N₀)).P.LT * Scales.Lb (Is (k + Sf.N₀)).P)) :
    (Is (k + Sf.N₀)).P.R < hiS hI Sf k p₀ / (4 * hiRX Sf k) ∧
    4 * (Is (k + Sf.N₀)).P.R ≤ hiS hI Sf k p₀ / (4 * hiRX Sf k) ∧
    (Is (k + Sf.N₀)).P.LT / 4 ≤ hiS hI Sf k p₀ / (4 * hiRX Sf k) ∧
    (Is (k + Sf.N₀)).P.LT / 64 ≤ hiS hI Sf k p₀ / (4 * hiRX Sf k) := by
  have hX0 : 0 < hiRX Sf k := by linarith
  have hT := (Is (k + Sf.N₀)).P.LT_pos
  have hsq := hiC_sqrt_eq Sf k
  have hs : hiRX Sf k ^ 8 * (Is (k + Sf.N₀)).P.LT < hiS hI Sf k p₀ := by rw [← hsq]; exact hreg
  have hRP := (Is (k + Sf.N₀)).P.R_pos
  have h4 : 4 * (Is (k + Sf.N₀)).P.R ≤ hiS hI Sf k p₀ / (4 * hiRX Sf k) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hX8 : hiRX Sf k ≤ hiRX Sf k ^ 8 := le_self_pow₀ (by linarith) (by norm_num)
  have h7 : (Is (k + Sf.N₀)).P.LT / 4 ≤ hiS hI Sf k p₀ / (4 * hiRX Sf k) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hX8 hT.le]
  refine ⟨by linarith, h4, h7, by linarith⟩

set_option maxHeartbeats 1600000 in
theorem hiC_phi_main (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (N₁ : ℕ) (Cr : ℝ), 0 ≤ Cr ∧ ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      Real.sqrt ((Is (k + Sf.N₀)).P.LT * Scales.Lb (Is (k + Sf.N₀)).P) < hiS hI Sf k p₀ →
      ∀ (m : FlatModel) (Rm : ℝ), 0 < Rm → ∀ v ∈ m.Adm Rm,
      (∀ y : E7, ‖y‖ ≤ 3 / 2 * m.rad v → 1 / (4 * hiRX Sf k) ≤
        infDist (v + y) (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀))) →
      holderENormOn 1 α₀ (ball v (m.rad v))
        (fun p ↦ (hiS hI Sf k p₀)⁻¹ ^ 3 • chartReading (hiPsi hI Sf k p₀ m Rm v) (Sf.datum hI k).φ p - stdPhi) ≤
        ENNReal.ofReal (Cr * hiErr Sf k) := by
  obtain ⟨K, K₂, N₀, hK, hK₂, hphi⟩ := hiC_phi_close hI hF
  obtain ⟨Nn, hnum⟩ := hiC_num hI K₂ hK₂
  obtain ⟨Nm, hnm⟩ := hiC_num_member hI
  refine ⟨max (max ⌈N₀⌉₊ Nn) Nm, 144 * K, by positivity, fun Sf hN k p₀ hreg m Rm hR' v hv hmarg => ?_⟩
  have hN0 : ⌈N₀⌉₊ ≤ Sf.N₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hNn : Nn ≤ Sf.N₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hNm : Nm ≤ Sf.N₀ := (le_max_right _ _).trans hN
  obtain ⟨hX2, hnumm⟩ := hnm Sf hNm k
  have hNreal : N₀ ≤ ((k + Sf.N₀ : ℕ) : ℝ) := by
    have h1 := Nat.le_ceil N₀
    have h2 : (⌈N₀⌉₊ : ℝ) ≤ ((k + Sf.N₀ : ℕ) : ℝ) := by
      exact_mod_cast hN0.trans (Nat.le_add_left _ k)
    linarith
  have hX0 : 0 < hiRX Sf k := by linarith
  have hs0 := whn_s_pos hI Sf k p₀
  have hsLb := whn_s_le_Lb hI Sf k p₀
  obtain ⟨hc1, hc4, hc7, hc64⟩ := hiC_geom hI Sf k p₀ hreg hX2 hnumm
  have hdpos : 0 < infDist v m.L := lt_of_lt_of_le (one_div_pos.2 hR') hv.2
  have hrad : 0 < m.rad v := by unfold FlatModel.rad; exact lt_min one_pos (by linarith)
  have hrad1 : m.rad v ≤ 1 := min_le_left _ _
  set c := hiS hI Sf k p₀ / (4 * hiRX Sf k) with hcdef
  have hmarc : ∀ y : E7, ‖y‖ ≤ 3 / 2 * m.rad v → c ≤ hiS hI Sf k p₀ * infDist (v + y)
      (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) := by
    intro y hy
    have := hmarg y hy
    calc c = hiS hI Sf k p₀ * (1 / (4 * hiRX Sf k)) := by rw [hcdef]; ring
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
  obtain ⟨hmρ, hB, hK2⟩ := hnum Sf hNn k (hiS hI Sf k p₀) (2 * hiRX Sf k) hs0 hsLb (by linarith) le_rfl
  have hvr : ∀ q ∈ ball (0 : E7) (m.rad v), hiS hI Sf k p₀ / (2 * (2 * hiRX Sf k)) ≤ varrho (Is (k + Sf.N₀)).P
      (toE6.symm (abxBase (Is (k + Sf.N₀)).P (hiS hI Sf k p₀)
        (toE6 (bulkProj (Is (k + Sf.N₀)).D (mdlCentre (Is (k + Sf.N₀)) p₀ (hiS hI Sf k p₀) v))) q)) := by
    intro q hq
    have e : hiS hI Sf k p₀ / (2 * (2 * hiRX Sf k)) = c := by rw [hcdef]; ring
    rw [e]
    refine le_min (hrmq q hq) ?_
    have : c ≤ hiS hI Sf k p₀ := by
      rw [hcdef, div_le_iff₀ (by positivity)]; nlinarith [hs0]
    exact this.trans hsLb
  obtain ⟨hcd, f0, f1, f2⟩ := hphi (k + Sf.N₀) hNreal (hiS hI Sf k p₀) hs0 hmρ (2 * hiRX Sf k) (by linarith)
    (mdlCentre (Is (k + Sf.N₀)) p₀ (hiS hI Sf k p₀) v) hrad hrad1 hΦM hdom hG
    (fun q hq => hc64.trans (hrmq q hq)) hvr hK2
  set b : ℝ := 36 * K * hiErr Sf k with hb
  have hb0 : 0 ≤ b := by have := hiErr_nonneg Sf k; positivity
  have hKb : K * ((2 * hiRX Sf k) ^ 3 * (Scales.mt (Is (k + Sf.N₀)).P * hiS hI Sf k p₀ +
      Scales.ε (Is (k + Sf.N₀)).P * Real.log (1 / Scales.ε (Is (k + Sf.N₀)).P) * (2 * hiRX Sf k))) ≤ b := by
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


set_option maxHeartbeats 1600000 in
theorem hiC_kern_main (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (N₁ : ℕ) (Cr : ℝ), 0 ≤ Cr ∧ ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      Real.sqrt ((Is (k + Sf.N₀)).P.LT * Scales.Lb (Is (k + Sf.N₀)).P) < hiS hI Sf k p₀ →
      ∀ (m : FlatModel) (Rm : ℝ), 0 < Rm → ∀ v ∈ m.Adm Rm,
      (∀ y : E7, ‖y‖ ≤ 3 / 2 * m.rad v → 1 / (4 * hiRX Sf k) ≤
        infDist (v + y) (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀))) →
      ∀ (κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3), KernelSpec hI Sf κ → ∀ a : Fin 7,
      holderENormOn 1 0 (ball v (m.rad v))
        (fun p ↦ (hiS hI Sf k p₀)⁻¹ ^ 3 • chartReading (hiPsi hI Sf k p₀ m Rm v) (κ k a) p - kbStd a) ≤
        ENNReal.ofReal (Cr * hiErr Sf k) := by
  obtain ⟨K, K₂, N₀, hK, hK₂, hphi⟩ := hiC_kern_close hI hF
  obtain ⟨Nn, hnum⟩ := hiC_num hI K₂ hK₂
  obtain ⟨Nm, hnm⟩ := hiC_num_member hI
  refine ⟨max (max ⌈N₀⌉₊ Nn) Nm, 144 * K, by positivity, fun Sf hN k p₀ hreg m Rm hR' v hv hmarg κ hκ a => ?_⟩
  have hN0 : ⌈N₀⌉₊ ≤ Sf.N₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hNn : Nn ≤ Sf.N₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hNm : Nm ≤ Sf.N₀ := (le_max_right _ _).trans hN
  obtain ⟨hX2, hnumm⟩ := hnm Sf hNm k
  have hNreal : N₀ ≤ ((k + Sf.N₀ : ℕ) : ℝ) := by
    have h1 := Nat.le_ceil N₀
    have h2 : (⌈N₀⌉₊ : ℝ) ≤ ((k + Sf.N₀ : ℕ) : ℝ) := by
      exact_mod_cast hN0.trans (Nat.le_add_left _ k)
    linarith
  have hX0 : 0 < hiRX Sf k := by linarith
  have hs0 := whn_s_pos hI Sf k p₀
  have hsLb := whn_s_le_Lb hI Sf k p₀
  obtain ⟨hc1, hc4, hc7, hc64⟩ := hiC_geom hI Sf k p₀ hreg hX2 hnumm
  have hdpos : 0 < infDist v m.L := lt_of_lt_of_le (one_div_pos.2 hR') hv.2
  have hrad : 0 < m.rad v := by unfold FlatModel.rad; exact lt_min one_pos (by linarith)
  have hrad1 : m.rad v ≤ 1 := min_le_left _ _
  set c := hiS hI Sf k p₀ / (4 * hiRX Sf k) with hcdef
  have hmarc : ∀ y : E7, ‖y‖ ≤ 3 / 2 * m.rad v → c ≤ hiS hI Sf k p₀ * infDist (v + y)
      (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) := by
    intro y hy
    have := hmarg y hy
    calc c = hiS hI Sf k p₀ * (1 / (4 * hiRX Sf k)) := by rw [hcdef]; ring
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
  obtain ⟨hmρ, hB, hK2⟩ := hnum Sf hNn k (hiS hI Sf k p₀) (2 * hiRX Sf k) hs0 hsLb (by linarith) le_rfl
  have hvr : ∀ q ∈ ball (0 : E7) (m.rad v), hiS hI Sf k p₀ / (2 * (2 * hiRX Sf k)) ≤ varrho (Is (k + Sf.N₀)).P
      (toE6.symm (abxBase (Is (k + Sf.N₀)).P (hiS hI Sf k p₀)
        (toE6 (bulkProj (Is (k + Sf.N₀)).D (mdlCentre (Is (k + Sf.N₀)) p₀ (hiS hI Sf k p₀) v))) q)) := by
    intro q hq
    have e : hiS hI Sf k p₀ / (2 * (2 * hiRX Sf k)) = c := by rw [hcdef]; ring
    rw [e]
    refine le_min (hrmq q hq) ?_
    have : c ≤ hiS hI Sf k p₀ := by
      rw [hcdef, div_le_iff₀ (by positivity)]; nlinarith [hs0]
    exact this.trans hsLb
  obtain ⟨hcd, f0, f1, f2⟩ := (hphi (k + Sf.N₀) hNreal (hiS hI Sf k p₀) hs0 hmρ (2 * hiRX Sf k) (by linarith)
    (mdlCentre (Is (k + Sf.N₀)) p₀ (hiS hI Sf k p₀) v) hrad hrad1 hΦM hdom hG
    (fun q hq => hc64.trans (hrmq q hq)) hvr hK2) a
  set b : ℝ := 36 * K * hiErr Sf k with hb
  have hb0 : 0 ≤ b := by have := hiErr_nonneg Sf k; positivity
  have hKb : K * ((2 * hiRX Sf k) ^ 3 * (Scales.mt (Is (k + Sf.N₀)).P * hiS hI Sf k p₀ +
      Scales.ε (Is (k + Sf.N₀)).P * Real.log (1 / Scales.ε (Is (k + Sf.N₀)).P) * (2 * hiRX Sf k))) ≤ b := by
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

end Approx
end EinsteinSmallDiameter
