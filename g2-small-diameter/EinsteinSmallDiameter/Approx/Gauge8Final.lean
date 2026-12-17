import EinsteinSmallDiameter.Approx.GlocBound6

/-!
# The radial gauge lemma, final statements

`Gauge8.lean` cannot import `GlocBound*` (cycle), so the proved bound and its weak form live here.
Consumers of the gauge bound import this file and use `Gauge8.gauge8_bound` / `Gauge8.gauge8_bound_weak`.
-/

namespace EinsteinSmallDiameter
namespace Approx
namespace Gauge8

open Construction Nil

variable {Is : ℕ → ConstructionInput}

/-- **Radial gauge lemma.** `|A_F(n,X)(u,v)| ≤ C m̃ L_T (|λ(u)|₁ + ‖v‖)` on `‖X‖ < 2r_c`, uniformly in `N ≥ N₀`. -/
theorem gauge8_bound (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ ∀ N, N₀ ≤ N → ∀ (Fm : Fam) (n X u v : E3), ‖X‖ < 2 * Scales.rc (Is N).P →
      |(Is N).N.A Fm (n, X) (u, v)| ≤
        C * Scales.mt (Is N).P * (Is N).P.LT * (lamNormE (Is N).P n u + ‖v‖) :=
  gauge8_bound_proved hI hF

/-- The weak form: `|A_F(n,X)(u,v)| ≤ C (|λ(u)|₁ + ‖v‖)`, the form used by `prod_coframe_band'`. -/
theorem gauge8_bound_weak (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ ∀ N, N₀ ≤ N → ∀ (Fm : Fam) (n X u v : E3), ‖X‖ < 2 * Scales.rc (Is N).P →
      |(Is N).N.A Fm (n, X) (u, v)| ≤ C * (lamNormE (Is N).P n u + ‖v‖) := by
  obtain ⟨C, N₀, hC, h⟩ := gauge8_bound hI hF
  refine ⟨C, N₀, hC, fun N hN Fm n X u v hX => ?_⟩
  refine (h N hN Fm n X u v hX).trans ?_
  have hm : Scales.mt (Is N).P * (Is N).P.LT ≤ 1 / 32 := mt_mul_LT_le _
  have hnn : 0 ≤ lamNormE (Is N).P n u + ‖v‖ := by
    unfold lamNormE
    have := norm_nonneg v
    have := abs_nonneg ((Is N).P.LT * (u 0 - n 1 * u 2))
    have := abs_nonneg ((Is N).P.L2 * u 1)
    have := abs_nonneg ((Is N).P.L3 * u 2)
    linarith
  calc C * Scales.mt (Is N).P * (Is N).P.LT * (lamNormE (Is N).P n u + ‖v‖)
      = C * (Scales.mt (Is N).P * (Is N).P.LT) * (lamNormE (Is N).P n u + ‖v‖) := by ring
    _ ≤ C * 1 * (lamNormE (Is N).P n u + ‖v‖) := by gcongr; linarith
    _ = _ := by ring

end Gauge8
end Approx
end EinsteinSmallDiameter
