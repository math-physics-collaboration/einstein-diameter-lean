import EinsteinSmallDiameter.Approx.ReducedMid5

/-!
# `kd_mid`, part 6: assembly (`rmid_kd_mid` = statement of `ReducedSplit.kd_mid`)
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter

namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil BulkTorsion RminLip

variable {Is : ℕ → ConstructionInput}

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- Arithmetic of the mid region. -/
theorem rmid_arith (c K Cd CF I g m sn s4n Fn : ℝ) (hc : 0 ≤ c) (hK : 0 ≤ K) (hCd : 0 ≤ Cd) (hCF : 0 ≤ CF)
    (hI : 0 ≤ I) (hg : 0 ≤ g) (hm : 0 ≤ m) (hs : sn ≤ K * I) (hs4 : s4n ≤ Cd * (Fn + m))
    (hF : Fn ≤ CF * (g + m)) :
    sn * c * c ^ 3 + s4n * c ^ 4 ≤ c ^ 4 * (K + Cd * (CF + 1)) * (I + g + m) := by
  have hc4 : 0 ≤ c ^ 4 := by positivity
  have h1 : s4n ≤ Cd * (CF * (g + m) + m) := hs4.trans (mul_le_mul_of_nonneg_left (by linarith) hCd)
  have h2 : CF * (g + m) + m ≤ (CF + 1) * (I + g + m) := by nlinarith [mul_nonneg hCF hI]
  have h3 : s4n ≤ Cd * ((CF + 1) * (I + g + m)) := h1.trans (mul_le_mul_of_nonneg_left h2 hCd)
  have h4 : sn ≤ K * (I + g + m) := hs.trans (mul_le_mul_of_nonneg_left (by linarith) hK)
  have e : sn * c * c ^ 3 = sn * c ^ 4 := by ring
  rw [e]
  have h5 : sn + s4n ≤ (K + Cd * (CF + 1)) * (I + g + m) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h5 hc4]

/-- **`kd_mid`** (statement of `ReducedSplit.kd_mid`). Inputs underneath: `app_coframe_band` (its lemma `prod_coframe_band'`). -/
theorem rmid_kd_mid (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah)
    (κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3) (hκ : KernelSpec hI Sf κ) :
    ∃ (C : ℝ) (k₀ : ℕ), ∀ k, k₀ ≤ k → ∀ a (x : (Sf.datum hI k).M),
      2 * (Is (k + Sf.N₀)).P.R ≤ (Sf.datum hI k).r x → (Sf.datum hI k).r x ≤ (Sf.datum hI k).LT / 4 →
      formNorm ((Sf.datum hI k).φ x) (atPoint (k := 4) (TauCeti.mextDeriv (κ k a)) x) ≤
        C * (redBound' (Sf.datum hI k) (Is (k + Sf.N₀)).P.R x + |(Sf.datum hI k).τ₀|) := by
  obtain ⟨Cm, k₀, hCm1, hband⟩ := app_coframe_band hI hF Sf Yc hY
  obtain ⟨Cd, hCd0, hCd⟩ := rfc_dk_frame
  obtain ⟨CF, NF, hCF0, hCF⟩ := rmid_F_frame hI hF
  obtain ⟨K, hK0, hK⟩ := rml_cutoff_deriv_bound
  obtain ⟨R₁, hR₁0, hRe⟩ := hI.R_eq
  obtain ⟨kF, hkF⟩ := bt_index_large NF Sf.N₀
  have hC0 : 0 ≤ Cm := by linarith
  refine ⟨Real.sqrt Cm ^ 4 * (K + Cd * (CF + 1)), max k₀ kF, fun k hk a x h2R hr4 => ?_⟩
  have hk0 : k₀ ≤ k := (le_max_left _ _).trans hk
  have hkF' : NF ≤ ((k + Sf.N₀ : ℕ) : ℝ) := hkF k ((le_max_right _ _).trans hk)
  have hRpos := (Is (k + Sf.N₀)).P.R_pos
  have hRr : (Is (k + Sf.N₀)).P.R < (Sf.datum hI k).r x := by linarith
  obtain ⟨p, rfl⟩ := bulkMap_onto (Is (k + Sf.N₀)) x hRr
  have hpb := bulkMap_radius (Is (k + Sf.N₀)) p
  obtain ⟨A', hA'⟩ := (Sf.datum hI k).positive (bulkMap (Is (k + Sf.N₀)) p)
  have hinv := (bulkMap_localDiffeo (Is (k + Sf.N₀))).isInvertible_mfderiv (by simp) p
  obtain ⟨L0, hL⟩ := hinv
  let L : E7 ≃L[ℝ] E7 := L0
  have hLv : ∀ v : E7, mfderiv 𝓘₇ 𝓘₇ (bulkMap (Is (k + Sf.N₀))) p v = L v := fun v => by
    rw [← hL]; rfl
  have hrx : (Sf.datum hI k).r (Sf.bulkMapD hI k p) = rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3
      (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D p) := hpb
  have h2R' : 2 * (Is (k + Sf.N₀)).P.R ≤ (Sf.datum hI k).r (Sf.bulkMapD hI k p) := h2R
  have hx' : (Sf.datum hI k).r (Sf.bulkMapD hI k p) ≤ (Sf.datum hI k).LT / 4 := hr4
  have hLT4 : (Sf.datum hI k).LT = (Is (k + Sf.N₀)).P.LT := rfl
  have hrmin2 : 2 * (Is (k + Sf.N₀)).P.R ≤ rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3
      (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D p) := by rw [← hrx]; exact h2R'
  have hrmin4 : rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3
      (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D p) ≤ (Is (k + Sf.N₀)).P.LT / 4 := by
    rw [← hrx]; exact hx'
  have hb := hband k hk0 p ((min_le_left _ _).trans hrmin2)
    (by
      have : (Is (k + Sf.N₀)).P.LT / 4 = 2 * Scales.rc (Is (k + Sf.N₀)).P := by unfold Scales.rc; ring
      rw [← this]; exact hrmin4)
  have hcof : ∀ v, coframeSq p v ≤ Cm * ‖A' (L v)‖ ^ 2 := by
    intro v
    have h1 := (hb v).1
    have e1 : atPoint (Sf.S k).φ (bulkMap (Is (k + Sf.N₀)) p) = pullAlt (A' : E7 →L[ℝ] E7) stdPhi := hA'
    have hfi := rfk_fi A' (L v)
    rw [hLv v, e1] at h1
    rw [hfi] at h1
    have := mul_le_mul_of_nonneg_left h1 hC0
    rw [← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul] at this
    exact this
  -- cut-off, d k_a and the curvature
  obtain ⟨hmd, s, hs, hsn⟩ := rmid_cutoff_pt (Is (k + Sf.N₀)) K hK0 hK p hrmin2
  obtain ⟨s4, hs4, hs4n⟩ := hCd (Is (k + Sf.N₀)) a p
  have hF1 := hCF (k + Sf.N₀) hkF' p hrmin2 hrmin4
  have hpt := rmid_pt (Is (k + Sf.N₀)) (Sf.S k) (κ k a) (hκ k a).1 a (hκ k a).2.1 p A' L hA' hLv Cm hC0 hcof
    hmd s hs s4 hs4
  have hgoal : formNorm ((Sf.datum hI k).φ (bulkMap (Is (k + Sf.N₀)) p))
      (atPoint (k := 4) (TauCeti.mextDeriv (κ k a)) (bulkMap (Is (k + Sf.N₀)) p)) =
      formNorm (atPoint (Sf.S k).φ (bulkMap (Is (k + Sf.N₀)) p))
      (atPoint (k := 4) (TauCeti.mextDeriv (κ k a)) (bulkMap (Is (k + Sf.N₀)) p)) := rfl
  rw [hgoal]
  refine hpt.trans ?_
  have hmt := mt_pos (Is (k + Sf.N₀)).P
  have hgs := (Is (k + Sf.N₀)).P.gs_pos
  have hτ : |(Sf.datum hI k).τ₀| = 2 * Scales.mt (Is (k + Sf.N₀)).P := by
    show |Scales.τ₀ (Is (k + Sf.N₀)).P| = _
    unfold Scales.τ₀
    rw [show (-2 * Scales.mt (Is (k + Sf.N₀)).P) = -(2 * Scales.mt (Is (k + Sf.N₀)).P) by ring, abs_neg,
      abs_of_pos (by positivity)]
  have hR₁ := rfm_R₁_gt_two (Is (k + Sf.N₀)) (hRe (k + Sf.N₀))
  have hscale := rmid_scale (Sf.datum hI k) (Is (k + Sf.N₀)).P.R R₁ (Scales.mt (Is (k + Sf.N₀)).P)
    (bulkMap (Is (k + Sf.N₀)) p) hτ hmt.le (hRe (k + Sf.N₀)) (by linarith) h2R' hx' (lb_ge_LT (Is (k + Sf.N₀)).P)
  have hrx2 : (Sf.datum hI k).r (bulkMap (Is (k + Sf.N₀)) p) = rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3
      (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D p) := hpb
  rw [hrx2] at hscale
  have hI0 : 0 ≤ (if rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
      (bulkProj (Is (k + Sf.N₀)).D p) ≤ 4 * (Is (k + Sf.N₀)).P.R then (Is (k + Sf.N₀)).P.R⁻¹ else 0) := by
    split_ifs
    · exact (inv_pos.2 hRpos).le
    · exact le_rfl
  have hrr : 0 < rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
      (bulkProj (Is (k + Sf.N₀)).D p) := by linarith
  have hA := rmid_arith (Real.sqrt Cm) K Cd CF _ ((Is (k + Sf.N₀)).P.gs / (rmin (Is (k + Sf.N₀)).P.L2
      (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D p)) ^ 2)
    (Scales.mt (Is (k + Sf.N₀)).P) ‖s‖ ‖s4‖ _ (Real.sqrt_nonneg _) hK0 hCd0 hCF0 hI0 (by positivity) hmt.le hsn
    hs4n hF1
  refine hA.trans ?_
  have hnn : 0 ≤ Real.sqrt Cm ^ 4 * (K + Cd * (CF + 1)) := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hnn
  have : (Sf.datum hI k).gs = (Is (k + Sf.N₀)).P.gs := rfl
  exact hscale

end Approx
end EinsteinSmallDiameter
