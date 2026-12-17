import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighReadingAuxC9

/-!
# Reading lemmas, `C³` lemmas, part 2

`hiC_c3_main`: model-independent core; `hiC_hiV_reading_c3`, `hiC_hiIV_reading_c3`: the statements of `hiV_reading_c3`,
`hiIV_reading_c3` of `AtlasModelsC3Leaves.lean` under primed names.
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Set Filter Topology Bundle Manifold Metric

set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 3

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models Curv RminLip BulkTorsion ChartNorm Construction.AHEndModel

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

set_option maxHeartbeats 1600000 in
theorem hiC_c3_main (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (N₁ : ℕ) (Cc : ℝ), 1 ≤ Cc ∧ ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      Real.sqrt ((Is (k + Sf.N₀)).P.LT * Scales.Lb (Is (k + Sf.N₀)).P) < hiS hI Sf k p₀ →
      ∀ (m : FlatModel) (Rm : ℝ), 0 < Rm → ∀ v ∈ m.Adm Rm,
      (∀ y : E7, ‖y‖ ≤ 3 / 2 * m.rad v → 1 / (4 * hiRX Sf k) ≤
        infDist (v + y) (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀))) →
      ContDiffOn ℝ 3 (fun p ↦ (hiS hI Sf k p₀)⁻¹ ^ 3 • chartReading (hiPsi hI Sf k p₀ m Rm v) (Sf.datum hI k).φ p)
        (ball v (m.rad v)) ∧
      (∀ j ≤ 3, ∀ p ∈ ball v (m.rad v), ‖iteratedFDeriv ℝ j
        (fun p ↦ (hiS hI Sf k p₀)⁻¹ ^ 3 • chartReading (hiPsi hI Sf k p₀ m Rm v) (Sf.datum hI k).φ p) p‖ ≤ Cc) ∧
      (∀ p ∈ ball v (m.rad v),
        IsPositive ((hiS hI Sf k p₀)⁻¹ ^ 3 • chartReading (hiPsi hI Sf k p₀ m Rm v) (Sf.datum hI k).φ p) ∧
        ∀ w : E7, Cc⁻¹ * ‖w‖ ^ 2 ≤ ‖frame ((hiS hI Sf k p₀)⁻¹ ^ 3 • chartReading (hiPsi hI Sf k p₀ m Rm v) (Sf.datum hI k).φ p) w‖ ^ 2) := by
  obtain ⟨A, K₂, N₀, hA, hK₂, hphi⟩ := hiC_phi_c3 hI hF
  obtain ⟨Nn, hnum⟩ := hiC_num hI K₂ hK₂
  obtain ⟨Nm, hnm⟩ := hiC_num_member hI
  refine ⟨max (max ⌈N₀⌉₊ Nn) Nm, A, hA, fun Sf hN k p₀ hreg m Rm hR' v hv hmarg => ?_⟩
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
  obtain ⟨hcd, f1, f2⟩ := hphi (k + Sf.N₀) hNreal (hiS hI Sf k p₀) hs0 hmρ (2 * hiRX Sf k) (by linarith)
    (mdlCentre (Is (k + Sf.N₀)) p₀ (hiS hI Sf k p₀) v) hrad hrad1 hΦM hdom hG
    (fun q hq => hc64.trans (hrmq q hq)) hvr hK2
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
  set F₀ : E7 → Alt 3 := fun q => (hiS hI Sf k p₀)⁻¹ ^ 3 • chartReading (hiPhi0 hI Sf k p₀ v) (phiAdd (Is (k + Sf.N₀))) q with hF₀
  set F : E7 → Alt 3 := fun p => (hiS hI Sf k p₀)⁻¹ ^ 3 • chartReading (hiPsi hI Sf k p₀ m Rm v) (Sf.datum hI k).φ p with hFdef
  have hcongr : ∀ p ∈ ball v (m.rad v), F p = F₀ (p - v) := by
    intro p hp
    show (hiS hI Sf k p₀)⁻¹ ^ 3 • chartReading (hiPsi hI Sf k p₀ m Rm v) (Sf.datum hI k).φ p = _
    rw [hiC_read_phi hI Sf k p₀ m Rm v hv hΦsm hΦM hrad hfar p hp]
  have hmem : ∀ p ∈ ball v (m.rad v), p - v ∈ ball (0 : E7) (m.rad v) := fun p hp => by
    rw [mem_ball_zero_iff, ← dist_eq_norm]; exact mem_ball.1 hp
  have hev : ∀ x ∈ ball v (m.rad v), F =ᶠ[nhds x] fun p => F₀ (p - v) := fun x hx => by
    filter_upwards [isOpen_ball.mem_nhds hx] with p hp using hcongr p hp
  refine ⟨?_, fun j hj p hp => ?_, fun p hp => ?_⟩
  · have : ContDiffOn ℝ 3 (fun p => F₀ (p - v)) (ball v (m.rad v)) :=
      hcd.comp (contDiffOn_id.sub contDiffOn_const) (fun p hp => hmem p hp)
    exact this.congr hcongr
  · have h1 := ((hev p hp).iteratedFDeriv ℝ j).self_of_nhds
    show ‖iteratedFDeriv ℝ j F p‖ ≤ A
    rw [h1, iteratedFDeriv_comp_sub]
    exact f1 _ (hmem p hp) j hj
  · show IsPositive (F p) ∧ ∀ w : E7, A⁻¹ * ‖w‖ ^ 2 ≤ ‖frame (F p) w‖ ^ 2
    rw [hcongr p hp]
    exact f2 _ (hmem p hp)


theorem hiC_hiV_reading_c3 (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cc : ℝ), 1 ≤ Cc ∧ ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
        ∀ v ∈ (hiMV hI Sf k p₀).Adm R,
          ContDiffOn ℝ 3 (fun p ↦ ((Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀))⁻¹ ^ 3 • chartReading ((hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) v) (Sf.datum hI k).φ p) (ball v ((hiMV hI Sf k p₀).rad v)) ∧
          (∀ j ≤ 3, ∀ p ∈ ball v ((hiMV hI Sf k p₀).rad v), ‖iteratedFDeriv ℝ j (fun p ↦ ((Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀))⁻¹ ^ 3 • chartReading ((hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) v) (Sf.datum hI k).φ p) p‖ ≤ Cc) ∧
          (∀ p ∈ ball v ((hiMV hI Sf k p₀).rad v),
            IsPositive (((Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀))⁻¹ ^ 3 • chartReading ((hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) v) (Sf.datum hI k).φ p) ∧
            ∀ w : E7, Cc⁻¹ * ‖w‖ ^ 2 ≤ ‖frame (((Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀))⁻¹ ^ 3 • chartReading ((hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) v) (Sf.datum hI k).φ p) w‖ ^ 2) := by
  obtain ⟨N₁, Cc, hCc, h⟩ := hiC_c3_main hI hF
  refine ⟨N₁, Cc, hCc, fun Sf hT k p₀ hreg R hRlo hRhi v hv => ?_⟩
  have hR : 0 < R := by linarith [four_lt_modelRlo Yc.ah]
  exact h Sf hT.2.2.2 k p₀ hreg (hiMV hI Sf k p₀) R hR v hv (hiC_mar_V hI Sf k p₀ hR hRhi v hv)

theorem hiC_hiIV_reading_c3 (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cc : ℝ), 1 ≤ Cc ∧ ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t →
      ∀ hne : (hiCl hI Sf k p₀ t).Nonempty, ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
        ∀ v ∈ (hiMIV hI Sf k p₀ t hne).Adm (min R (modelS t)),
          ContDiffOn ℝ 3 (fun p ↦ ((Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀))⁻¹ ^ 3 • chartReading ((hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) v) (Sf.datum hI k).φ p) (ball v ((hiMIV hI Sf k p₀ t hne).rad v)) ∧
          (∀ j ≤ 3, ∀ p ∈ ball v ((hiMIV hI Sf k p₀ t hne).rad v), ‖iteratedFDeriv ℝ j (fun p ↦ ((Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀))⁻¹ ^ 3 • chartReading ((hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) v) (Sf.datum hI k).φ p) p‖ ≤ Cc) ∧
          (∀ p ∈ ball v ((hiMIV hI Sf k p₀ t hne).rad v),
            IsPositive (((Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀))⁻¹ ^ 3 • chartReading ((hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) v) (Sf.datum hI k).φ p) ∧
            ∀ w : E7, Cc⁻¹ * ‖w‖ ^ 2 ≤ ‖frame (((Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀))⁻¹ ^ 3 • chartReading ((hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) v) (Sf.datum hI k).φ p) w‖ ^ 2) := by
  obtain ⟨N₁, Cc, hCc, h⟩ := hiC_c3_main hI hF
  refine ⟨N₁, Cc, hCc, fun Sf hT k p₀ hreg t ht hc hne R hRlo hRhi v hv => ?_⟩
  have hR4 : 4 < R := (four_lt_modelRlo Yc.ah).trans_le hRlo
  have hR : 0 < R := by linarith
  have hS2 := whl_modelS_ge t ht
  have hRm : 0 < min R (modelS t) := lt_min hR (by linarith)
  exact h Sf hT.2.2.2 k p₀ hreg (hiMIV hI Sf k p₀ t hne) (min R (modelS t)) hRm v hv
    (hiC_mar_IV hI Sf k p₀ t ht hne hR hRhi (by linarith) v hv)

end Approx
end EinsteinSmallDiameter
