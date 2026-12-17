import EinsteinSmallDiameter.Approx.AtlasModelsArrNear2

/-!
# Array near-plane analysis, file 4: R1 `tra_theta_close`

`tra_theta_close'` has the statement of the lemma R1 `tra_theta_close` (`AtlasModelsTransArrGeom`; this file cannot import
it; `traE` is written out). It is `arrN_theta` with `j ≤ 1` and `rad v ≥ 1/(2Rm)` (from `Adm`): `g_s/(s rad^{1+j}) ≤ 4 g_s Rm²/s`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNear

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

/-- `1/(2R) ≤ rad v ≤ 1` for `v ∈ Adm R`, `R ≥ 1/2`. -/
theorem rad_bounds (m : FlatModel) {R : ℝ} (hR : 1 / 2 ≤ R) {v : E7} (hv : v ∈ m.Adm R) :
    1 / (2 * R) ≤ m.rad v ∧ m.rad v ≤ 1 := by
  have hd : 1 / R ≤ infDist v m.L := hv.2
  have hR0 : 0 < R := by linarith
  refine ⟨?_, min_le_left _ _⟩
  show 1 / (2 * R) ≤ min 1 (infDist v m.L / 2)
  refine le_min ?_ ?_
  · rw [div_le_one (by positivity)]; linarith
  · have : 1 / (2 * R) = (1 / R) / 2 := by field_simp
    rw [this]; linarith

/-- **R1 `tra_theta_close`** (from `arrN_theta`; same statement as the lemma). -/
theorem tra_theta_close' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Kθ : ℝ), 0 ≤ Kθ ∧ ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      ∀ v ∈ (arrM hI Sf k p₀ fr).Adm Rm,
        ContDiffOn ℝ 1 (traErr (Is (k + Sf.N₀)) (traPhi (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) v) (hiS hI Sf k p₀))
          (ball 0 (13 / 10 * (arrM hI Sf k p₀ fr).rad v)) ∧
        ∀ y ∈ ball (0 : E7) (13 / 10 * (arrM hI Sf k p₀ fr).rad v), ∀ j ≤ 1,
          ‖iteratedFDeriv ℝ j (traErr (Is (k + Sf.N₀)) (traPhi (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) v)
            (hiS hI Sf k p₀)) y‖ ≤ Kθ * (hiErr Sf k + (Is (k + Sf.N₀)).P.gs * Rm ^ 2 / hiS hI Sf k p₀) := by
  obtain ⟨N₁, Kθ, hKθ, hth⟩ := arrN_theta hI hF Yc hY C K Kt Cp
  refine ⟨N₁, 4 * Kθ, by positivity, fun Sf hT k p₀ fr Rm hA v hv => ?_⟩
  obtain ⟨hcd, hjet⟩ := hth Sf hT k p₀ fr Rm hA v hv
  refine ⟨hcd.of_le (by norm_num), fun y hy j hj => (hjet y hy j (by omega)).trans ?_⟩
  have hR2 : 2 ≤ Rm := hA.2.1
  obtain ⟨hr1, hr2⟩ := rad_bounds (arrM hI Sf k p₀ fr) (by linarith) hv
  set r := (arrM hI Sf k p₀ fr).rad v with hr
  set s := hiS hI Sf k p₀ with hs
  have hs0 : 0 < s := (hi_scale hI Sf k p₀).pos
  have hg := (Is (k + Sf.N₀)).P.gs_pos
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr1
  have hhi := hiErr_nonneg Sf k
  have hpow : 1 / (4 * Rm ^ 2) ≤ r ^ (j + 1) := by
    have h1 : r ^ 2 ≤ r ^ (j + 1) := pow_le_pow_of_le_one hr0.le hr2 (by omega)
    have h2 : (1 / (2 * Rm)) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by positivity) hr1 2
    have h3 : (1 / (2 * Rm)) ^ 2 = 1 / (4 * Rm ^ 2) := by field_simp; ring
    linarith
  have hkey : (Is (k + Sf.N₀)).P.gs / (s * r ^ (j + 1)) ≤ 4 * ((Is (k + Sf.N₀)).P.gs * Rm ^ 2 / s) := by
    rw [div_le_iff₀ (by positivity)]
    have : 4 * ((Is (k + Sf.N₀)).P.gs * Rm ^ 2 / s) * (s * r ^ (j + 1)) =
        (Is (k + Sf.N₀)).P.gs * (4 * Rm ^ 2 * r ^ (j + 1)) := by field_simp
    rw [this]
    have h4 : 1 ≤ 4 * Rm ^ 2 * r ^ (j + 1) := by
      have := mul_le_mul_of_nonneg_left hpow (by positivity : (0:ℝ) ≤ 4 * Rm ^ 2)
      rwa [show 4 * Rm ^ 2 * (1 / (4 * Rm ^ 2)) = 1 by field_simp] at this
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hkey hKθ]

end ArrNear
end Approx
end EinsteinSmallDiameter
