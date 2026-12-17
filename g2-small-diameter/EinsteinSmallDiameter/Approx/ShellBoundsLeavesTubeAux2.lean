import EinsteinSmallDiameter.Approx.ShellBoundsLeavesTorsion
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesLoc
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesCut
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesTubeAux6

/-!
# Aux2 of `ShellBoundsLeavesTube`

`sblu_tube_pointRef'`: the `PointRef` bound with a constant `Ke(A)` (with
`e = r_c·err` exactly the statement is false: the shell data only carry bounds `K(A)·r_c·err` with an arbitrary `K`),
and `sblu_tubeData_bounds'` proved from it.
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

/-- The `PointRef` bound of `sblu_tube_pointRef'` (`sbluD_pointRef`, `ShellBoundsLeavesTubeAux6`). -/
theorem sblu_tube_pointRef' {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (hY : ∀ N, (Is N).AH = (Is 0).AH) (K : ℝ → ℝ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ (A₀ Ke : ℝ → ℝ) (N₀ : ℝ), (∀ A, 0 ≤ Ke A) ∧ ∀ N : ℕ, N₀ ≤ N → ∀ S : ShellData (Is N) K,
      S.err = C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) → ShellLow S →
      ∀ (GM : TauCeti.RoughForm 𝓘(ℝ, E7) (Is N).sevenManifold.M ℝ 2)
        (EM : TauCeti.RoughForm 𝓘(ℝ, E7) (Is N).sevenManifold.M ℝ 3),
      TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ GM → TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ EM →
      (∀ p : BulkCover (Is N).D, 3 * Scales.rc (Is N).P / 2 < rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT
          (bulkProj (Is N).D p) →
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) GM) p = 0 ∧
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) EM) p = 0) →
      (∀ F q, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap (Is N) F) GM) q = atPoint (shellG S F) q ∧
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap (Is N) F) EM) q = atPoint (shellE S F) q) →
      ∀ (Φ : E7 → BulkCover (Is N).D) (s A : ℝ), 0 < s → ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ →
      (∀ p ∈ ball (0 : E7) 1, Scales.rc (Is N).P ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D (Φ p)) ∧
        s ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D (Φ p))) →
      holderENormOn 3 0 (ball 0 1) (fun p ↦ s⁻¹ ^ 3 • chartReading Φ (phiAdd (Is N)) p) ≤ ENNReal.ofReal A →
      (∀ p ∈ ball (0 : E7) 1, ∀ v : E7,
        A⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (s⁻¹ ^ 3 • chartReading Φ (phiAdd (Is N)) p) v‖ ^ 2) →
      (∀ p ∈ ball (0 : E7) 1, IsPositive (s⁻¹ ^ 3 • chartReading Φ (phiAdd (Is N)) p)) →
      PointRef (phiAdd (Is N)) (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) GM) Φ s (A₀ A)
          (Ke A * (Scales.rc (Is N).P * S.err)) 3 ∧
        PointRef (phiAdd (Is N)) (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) EM) Φ s (A₀ A)
          (Ke A * (|Scales.τ₀ (Is N).P| * Scales.rc (Is N).P * S.err)) 3 :=
  sbluD_pointRef hI hF hY K C hC

/-- `sblu_tubeData_bounds` from `sblu_tube_pointRef'`. -/
theorem sblu_tubeData_bounds' {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (hY : ∀ N, (Is N).AH = (Is 0).AH) (K : ℝ → ℝ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ (Kt : ℝ → ℝ) (N₀ : ℝ), (∀ A, 0 ≤ Kt A) ∧ ∀ N : ℕ, N₀ ≤ N → ∀ S : ShellData (Is N) K,
      S.err = C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) → ShellLow S →
      ∀ (GM : TauCeti.RoughForm 𝓘(ℝ, E7) (Is N).sevenManifold.M ℝ 2)
        (EM : TauCeti.RoughForm 𝓘(ℝ, E7) (Is N).sevenManifold.M ℝ 3),
      TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ GM → TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ EM →
      (∀ p : BulkCover (Is N).D, 3 * Scales.rc (Is N).P / 2 < rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT
          (bulkProj (Is N).D p) →
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) GM) p = 0 ∧
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) EM) p = 0) →
      (∀ F q, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap (Is N) F) GM) q = atPoint (shellG S F) q ∧
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap (Is N) F) EM) q = atPoint (shellE S F) q) →
      BulkChartSmall (Is N) Kt (Scales.rc (Is N).P) (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) GM) 3
          (Scales.rc (Is N).P * S.err) ∧
        BulkChartSmall (Is N) Kt (Scales.rc (Is N).P) (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) EM) 3
          (|Scales.τ₀ (Is N).P| * Scales.rc (Is N).P * S.err) := by
  obtain ⟨A₀, Ke, N₀, hKe, hP⟩ := sblu_tube_pointRef' hI hF hY K C hC
  choose KG hKG0 hKG using fun A ↦ ccs_of_pointRef A (A₀ A) 2 3 le_rfl
  choose KE hKE0 hKE using fun A ↦ ccs_of_pointRef A (A₀ A) 3 3 le_rfl
  refine ⟨fun A ↦ max (KG A) (KE A) * Ke A, N₀, fun A ↦ mul_nonneg (le_max_of_le_left (hKG0 A)) (hKe A),
    fun N hN S herr hL GM EM hGs hEs hz hc ↦ ?_⟩
  have hε := fam_epsLog_nonneg hI N
  have herr0 : 0 ≤ S.err := by
    rw [herr]; have := mul_nonneg (by linarith : (0:ℝ) ≤ C) hε; linarith
  have hrc := sr_rc_pos (Is N)
  have e1 : 0 ≤ Scales.rc (Is N).P * S.err := mul_nonneg hrc.le herr0
  have e2 : 0 ≤ |Scales.τ₀ (Is N).P| * Scales.rc (Is N).P * S.err :=
    mul_nonneg (mul_nonneg (abs_nonneg _) hrc.le) herr0
  constructor
  · intro Φ s A hs hΦ hr hA1 hA2 hP'
    obtain ⟨hPG, -⟩ := hP N hN S herr hL GM EM hGs hEs hz hc Φ s A hs hΦ hr hA1 hA2 hP'
    refine (hKG A (BulkCover (Is N).D) (phiAdd (Is N)) _ Φ s _ hs (mul_nonneg (hKe A) e1) hA1 hA2 hP' hPG).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have := mul_nonneg (hKe A) e1
    nlinarith [le_max_left (KG A) (KE A), hKG0 A, hKe A]
  · intro Φ s A hs hΦ hr hA1 hA2 hP'
    obtain ⟨-, hPE⟩ := hP N hN S herr hL GM EM hGs hEs hz hc Φ s A hs hΦ hr hA1 hA2 hP'
    refine (hKE A (BulkCover (Is N).D) (phiAdd (Is N)) _ Φ s _ hs (mul_nonneg (hKe A) e2) hA1 hA2 hP' hPE).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have := mul_nonneg (hKe A) e2
    nlinarith [le_max_right (KG A) (KE A), hKE0 A, hKe A]

end Approx
end EinsteinSmallDiameter
