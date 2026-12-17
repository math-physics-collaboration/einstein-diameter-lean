import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingCrudeAux0
import EinsteinSmallDiameter.Approx.AtlasModelsCoreWeightAux1
import EinsteinSmallDiameter.Approx.PointRefChartsAux1

/-!
# AtlasModelsCoreReadingCrudeAuxW3b: Gibbons–Hawking facts for `crC_factor`

Three facts: `|ghX0 z| = |z|²` (`norm_ghX0`), homogeneity of `ghHopf`
(`ghHopf_smul`), and the `ycast` of `endMap` (`ycast_endMap`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace CrudeW3

open Construction Existence Nil Models Construction.AHEndModel

/-- The `ycast` of the end map. -/
theorem ycast_endMap {A B : AtiyahHitchinData} (h : A = B) (z : C2) : ycast h (A.endMap z) = B.endMap z := by
  subst h; rfl

/-- Homogeneity of the Hopf section: `hopf(c x) = √c hopf(x)` for `c > 0`. -/
theorem ghHopf_smul (north : Bool) (x : E3) {c : ℝ} (hc : 0 < c) :
    ghHopf north (c • x) = Real.sqrt c • ghHopf north x := by
  have hn : ‖c • x‖ = c * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  have h2 : (c • x) 2 = c * x 2 := rfl
  have h0 : (c • x) 0 = c * x 0 := rfl
  have h1 : (c • x) 1 = c * x 1 := rfl
  have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.2 hc).ne'
  have hsq : (Real.sqrt c : ℂ) ^ 2 = (c : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hc.le]
  unfold ghHopf
  cases north
  · simp only [Bool.false_eq_true, ite_false, hn, h0, h1, h2]
    have e : (c * ‖x‖ - c * x 2) / 2 = c * ((‖x‖ - x 2) / 2) := by ring
    rw [e, Real.sqrt_mul hc.le]
    refine Prod.ext ?_ ?_
    · show _ = ((Real.sqrt c : ℝ) : ℂ) * _
      by_cases hS : Real.sqrt ((‖x‖ - x 2) / 2) = 0
      · simp [hS]
      · have hS' : ((Real.sqrt ((‖x‖ - x 2) / 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hS
        have hsc' : ((Real.sqrt c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsc
        have e2 : (⟨c * x 0, -(c * x 1)⟩ : ℂ) = (c : ℂ) * ⟨x 0, -x 1⟩ := by
          apply Complex.ext <;> simp
        rw [e2, Complex.ofReal_mul]
        rw [← hsq]
        field_simp
    · show _ = ((Real.sqrt c : ℝ) : ℂ) * _
      rw [Complex.ofReal_mul]
  · simp only [ite_true, hn, h0, h1, h2]
    have e : (c * ‖x‖ + c * x 2) / 2 = c * ((‖x‖ + x 2) / 2) := by ring
    rw [e, Real.sqrt_mul hc.le]
    refine Prod.ext ?_ ?_
    · show _ = ((Real.sqrt c : ℝ) : ℂ) * _
      rw [Complex.ofReal_mul]
    · show _ = ((Real.sqrt c : ℝ) : ℂ) * _
      by_cases hS : Real.sqrt ((‖x‖ + x 2) / 2) = 0
      · simp [hS]
      · have hS' : ((Real.sqrt ((‖x‖ + x 2) / 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hS
        have hsc' : ((Real.sqrt c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsc
        have e2 : (⟨c * x 0, c * x 1⟩ : ℂ) = (c : ℂ) * ⟨x 0, x 1⟩ := by
          apply Complex.ext <;> simp
        rw [e2, Complex.ofReal_mul]
        rw [← hsq]
        field_simp

theorem ghZ_smul (north : Bool) (x : E3) (ψ : ℝ) {c : ℝ} (hc : 0 < c) :
    ghZ north (c • x) ψ = Real.sqrt c • ghZ north x ψ := by
  unfold ghZ
  rw [ghHopf_smul north x hc]
  exact smul_comm _ _ _

/-- The point of the ray: `ghZ` of a positive multiple of `x(z)` at the angle of `z` is `√c · z`. -/
theorem ghZ_ray (z : C2) (hz : 0 < sqNorm z) {c : ℝ} (hc : 0 < c) :
    ghZ (ghN0 z) (c • ghX0 z) (ghψ0 z) = Real.sqrt c • z := by
  rw [ghZ_smul _ _ _ hc, ghZ_centre z hz]

/-- The vector of `E4` with `w⁰ = 0` and `x`-part `v`. -/
noncomputable def embX3 (v : E3) : E4 := WithLp.toLp 2 ![0, v 0, v 1, v 2]

theorem embX3_zero (v : E3) : (embX3 v).ofLp 0 = 0 := rfl

theorem ghX3_embX3 (v : E3) : ghX3 (embX3 v) = v := by
  ext i; fin_cases i <;> rfl

theorem norm_embX3 (v : E3) : ‖embX3 v‖ = ‖v‖ := by
  have h1 : ‖embX3 v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [prc_E4_norm_sq]
    have : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]
    rw [this]
    show (0:ℝ) ^ 2 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = _
    ring
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by norm_num : (2:ℕ) ≠ 0)).1 h1

end CrudeW3
end Approx
end EinsteinSmallDiameter
