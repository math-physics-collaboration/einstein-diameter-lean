import EinsteinSmallDiameter.Approx.AtlasModelsArrReadingAux5
import EinsteinSmallDiameter.Approx.AtlasModelsArrReadingAux2

/-!
# Array reading, lemma A2′

`arr_reading'` is the statement of `arr_reading` with the error scale `arrErr3 = hiErr + g_s Rm³/s` in place of
`arrErr = hiErr + g_s Rm/s` (the lemma as stated is FALSE). Proof: pointwise jets of order `≤ 2` on the chart ball from `arrR_far_jets` (points near which `rmin ≥ 2r_c`) and
`arrR_near_jets` (points with `rmin < 2r_c`), glued by `arrR_glue` (continuity of the jets of the smooth reading), then
`arrR_holder_ball` (`rad v ≤ 1`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

theorem arrErr3_nonneg (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D)
    (Rm : ℝ) (hRm : 0 ≤ Rm) : 0 ≤ arrErr3 hI Sf k p₀ Rm := by
  unfold arrErr3
  have h1 := hiErr_nonneg Sf k
  have h2 := (Is (k + Sf.N₀)).P.gs_pos
  have h3 := whn_s_pos hI Sf k p₀
  positivity

/-- **A2′ (`arr_reading` with the scale `arrErr3`)**, follows from `arrR_far_jets`, `arrR_near_jets`, `arr_smooth'`. -/
theorem arr_reading' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Ca : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      ∀ E : ℝ, Ca * arrErr3 hI Sf k p₀ Rm ≤ E →
        ∀ v ∈ (arrM hI Sf k p₀ fr).Adm Rm, holderENormOn 1 α₀ (ball v ((arrM hI Sf k p₀ fr).rad v))
          (fun p ↦ ((Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀))⁻¹ ^ 3 • chartReading ((arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) v) (Sf.datum hI k).φ p - stdPhi) ≤ ENNReal.ofReal E := by
  obtain ⟨N₁f, Kf, hKf, hfar⟩ := arrR_far_jets hI hF Yc hY C K Kt Cp
  obtain ⟨N₁n, Kn, hKn, hnear⟩ := arrR_near_jets hI hF Yc hY C K Kt Cp
  obtain ⟨N₁s, hsm⟩ := arr_smooth' hI hF Yc hY C K Kt Cp
  refine ⟨max (max N₁f N₁n) N₁s, 4 * (Kf + Kn), fun Sf hT k p₀ fr Rm hA E hE v hv => ?_⟩
  have hTf : TailHyp C K Kt Cp N₁f Sf :=
    ⟨hT.1, hT.2.1, hT.2.2.1, le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT.2.2.2⟩
  have hTn : TailHyp C K Kt Cp N₁n Sf :=
    ⟨hT.1, hT.2.1, hT.2.2.1, le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT.2.2.2⟩
  have hTs : TailHyp C K Kt Cp N₁s Sf := ⟨hT.1, hT.2.1, hT.2.2.1, le_trans (le_max_right _ _) hT.2.2.2⟩
  have hR2 : 2 ≤ Rm := hA.2.1
  have he0 := arrErr3_nonneg hI Sf k p₀ Rm (by linarith)
  have hhiE : hiErr Sf k ≤ arrErr3 hI Sf k p₀ Rm := by
    unfold arrErr3
    have h2 := (Is (k + Sf.N₀)).P.gs_pos
    have h3 := whn_s_pos hI Sf k p₀
    have : 0 ≤ (Is (k + Sf.N₀)).P.gs * Rm ^ 3 / hiS hI Sf k p₀ := by positivity
    linarith
  set Fr := arrReadF hI Sf k p₀ fr Rm v with hFr
  have hFrc : ContDiff ℝ ∞ Fr := by
    have hΨ := hsm Sf hTs k p₀ fr Rm hA v
    have h1 := reading_cd_top _ hΨ _ (Sf.S k).smooth
    exact (h1.const_smul _).sub contDiff_const
  set b := (Kf + Kn) * arrErr3 hI Sf k p₀ Rm with hb
  have hjets : ∀ x ∈ ball v ((arrM hI Sf k p₀ fr).rad v), ∀ j ≤ 2, ‖iteratedFDeriv ℝ j Fr x‖ ≤ b := by
    refine arrR_glue isOpen_ball ((hFrc.of_le (by simp)).contDiffOn)
      (g := fun q => rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
        (bulkProj (Is (k + Sf.N₀)).D (arrUp (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) (arrM hI Sf k p₀ fr) v q)))
      (c := 2 * Scales.rc (Is (k + Sf.N₀)).P) ?_ ?_
    · intro x hx hev j hj
      refine (hfar Sf hTf k p₀ fr Rm hA v hv x hx hev j hj).trans ?_
      have : Kf * hiErr Sf k ≤ Kf * arrErr3 hI Sf k p₀ Rm := mul_le_mul_of_nonneg_left hhiE hKf
      nlinarith
    · intro x hx hlt j hj
      refine (hnear Sf hTn k p₀ fr Rm hA v hv x hx hlt j hj).trans ?_
      nlinarith
  have hrad : (arrM hI Sf k p₀ fr).rad v ≤ 1 := min_le_left _ _
  refine (arrR_holder_ball hrad ((hFrc.of_le (by simp)).contDiffOn) hjets).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [hb]; linarith

end Approx
end EinsteinSmallDiameter
