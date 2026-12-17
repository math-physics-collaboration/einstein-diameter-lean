import EinsteinSmallDiameter.Approx.ShellBoundsLeavesDefs
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesLoc
import EinsteinSmallDiameter.Approx.ShellSplitAux
import EinsteinSmallDiameter.Approx.ShellSplit
import EinsteinSmallDiameter.Approx.VerifyAux
import EinsteinSmallDiameter.Approx.ReducedFarStd

/-!
# `CoreChartSmall` of `ω − φ_prod` and pointwise closeness (helpers of `sblt_torsion_band`)

* `sbltB_tau_rc_le`: `|τ₀| r_c ≤ 1` (copy of `sblkx_tau_rc_le`, so as not to depend on the core files);
* `sbltB_E_small`: for shell data with the lower band, `ω_F − φ_prod = (φ_core − φ_prod) + dΓ + D` satisfies
  `CoreChartSmall K_E (3r_c/4) (2r_c) · 3 err`;
* `sbltB_close`: pointwise, `|ω_F − φ_prod|_{φ_prod}(q) ≤ δ` at every `q` with `0 < g_s r_Y`... in the band, for large `N`
  (from `sblo_pointwise`; the upper strictness `g_s r_Y < 2r_c = r₁` is automatic on `CoreCover`).
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

/-- `|τ₀| r_c ≤ 1` along the family. -/
theorem sbltB_tau_rc_le {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (N : ℕ) :
    |Scales.τ₀ (Is N).P| * Scales.rc (Is N).P ≤ 1 := by
  obtain ⟨N₁, h⟩ := famV_rel hI
  obtain ⟨hpos, ht, hsq, -, -, -⟩ := h N
  have hK : (1 : ℝ) ≤ ((N + N₁ : ℕ) : ℝ) := by exact_mod_cast hpos
  have hL2 := (Is N).P.L2_pos
  have hLT := (Is N).P.LT_pos
  have heq := hI.L2_eq_L3 N
  have hτ : |Scales.τ₀ (Is N).P| = (Is N).P.LT / (Is N).P.L2 ^ 2 := by
    unfold Scales.τ₀ Scales.mt
    rw [← heq, abs_of_neg (by
      have : 0 < (Is N).P.LT / (2 * (Is N).P.L2 * (Is N).P.L2) := by positivity
      linarith)]
    field_simp
  rw [hτ]
  unfold Scales.rc
  have : (Is N).P.LT / (Is N).P.L2 ^ 2 * ((Is N).P.LT / 8) = ((Is N).P.LT / (Is N).P.L2) ^ 2 / 8 := by
    field_simp
  rw [this, hsq, div_le_one (by norm_num : (0:ℝ) < 8), div_le_iff₀ (by positivity)]
  nlinarith

theorem sbltB_E_small {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (K : ℝ → ℝ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ KE : ℝ → ℝ, (∀ A, 0 ≤ KE A) ∧ ∀ N : ℕ, ∀ S : ShellData (Is N) K,
      S.err = C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) → ShellLow S → ∀ F : Fam,
      CoreChartSmall (Is N) KE (3 * Scales.rc (Is N).P / 4) (2 * Scales.rc (Is N).P)
        (fun q ↦ (atPoint (omegaOf S F) q - atPoint (phiProd (Is N).P (Is N).AH) q : Alt 3)) 3 S.err := by
  refine ⟨fun A ↦ |K A| + |K A| + |K A|, fun A ↦ by positivity, ?_⟩
  intro N S hS hL F
  have herr : 0 ≤ S.err := by
    rw [hS, mul_assoc]; exact mul_nonneg (by linarith) (fam_epsLog_nonneg hI N)
  have hrc := sr_rc_pos (Is N)
  have hτ := sbltB_tau_rc_le hI N
  have T1 : CoreChartSmall (Is N) K (3 * Scales.rc (Is N).P / 4) (2 * Scales.rc (Is N).P)
      (fun q ↦ (atPoint (phiCore (Is N) S.φ₁ F) q - atPoint (phiProd (Is N).P (Is N).AH) q : Alt 3)) 3 S.err :=
    ccs_mono (S.core_small F) (by linarith) le_rfl (fun A ↦ le_rfl)
  have T2 : CoreChartSmall (Is N) K (3 * Scales.rc (Is N).P / 4) (2 * Scales.rc (Is N).P)
      (fun q ↦ atPoint (k := 3) (TauCeti.mextDeriv (S.Γ F)) q) 3 S.err :=
    ccs_mono (hL.dΓ_small F) (by linarith) le_rfl (fun A ↦ le_rfl)
  have T3 : CoreChartSmall (Is N) (fun A ↦ |K A|) (3 * Scales.rc (Is N).P / 4) (2 * Scales.rc (Is N).P)
      (fun q ↦ (atPoint (S.D F) q : Alt 3)) 3 S.err :=
    ccs_mono (hL.D_small F) (by linarith) le_rfl (fun A ↦ by
      have h1 : K A * (|Scales.τ₀ (Is N).P| * Scales.rc (Is N).P * S.err) ≤ |K A| * S.err := by
        calc _ ≤ |K A| * (|Scales.τ₀ (Is N).P| * Scales.rc (Is N).P * S.err) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
          _ ≤ |K A| * (1 * S.err) := by gcongr
          _ = _ := by ring
      exact h1)
  have s1 : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞
      (fun q ↦ (atPoint (phiCore (Is N) S.φ₁ F) q - atPoint (phiProd (Is N).P (Is N).AH) q : Alt 3)) := by
    have h1 : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (phiCore (Is N) S.φ₁ F) :=
      phiCore_smooth (Is N) F S.φ₁ S.φ₁_smooth (phiProd_smooth _ _) (aCore_smooth hI N F)
    have := h1.add (phiProd_smooth (Is N).P (Is N).AH).neg
    have e : (fun q ↦ (atPoint (phiCore (Is N) S.φ₁ F) q - atPoint (phiProd (Is N).P (Is N).AH) q : Alt 3)) =
        phiCore (Is N) S.φ₁ F + -phiProd (Is N).P (Is N).AH := funext fun q ↦ sub_eq_add_neg _ _
    rw [e]; exact this
  have s2 : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞
      (fun q ↦ atPoint (k := 3) (TauCeti.mextDeriv (S.Γ F)) q) :=
    TauCeti.isSmoothForm_mextDeriv (p := ∞) (S.Γ_smooth F) (by simp)
  have s3 : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (fun q ↦ (atPoint (S.D F) q : Alt 3)) := S.D_smooth F
  have s12 : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞
      (fun q ↦ (atPoint (phiCore (Is N) S.φ₁ F) q - atPoint (phiProd (Is N).P (Is N).AH) q : Alt 3) +
        atPoint (k := 3) (TauCeti.mextDeriv (S.Γ F)) q) := s1.add s2
  have hmx : ∀ x : ℝ, max (x * S.err) 0 = |x| * S.err ∨ max (x * S.err) 0 ≤ |x| * S.err := fun x ↦
    Or.inr (max_le (mul_le_mul_of_nonneg_right (le_abs_self x) herr) (mul_nonneg (abs_nonneg _) herr))
  have hmx' : ∀ x : ℝ, max (x * S.err) 0 ≤ |x| * S.err := fun x ↦
    max_le (mul_le_mul_of_nonneg_right (le_abs_self x) herr) (mul_nonneg (abs_nonneg _) herr)
  have key1 := ccs_add (K₃ := fun A ↦ |K A| + |K A|) (e₃ := S.err) T1 T2 s1 s2
    (om₃ := fun q ↦ (atPoint (phiCore (Is N) S.φ₁ F) q - atPoint (phiProd (Is N).P (Is N).AH) q : Alt 3) +
      atPoint (k := 3) (TauCeti.mextDeriv (S.Γ F)) q) (fun q ↦ rfl)
    (fun A ↦ by nlinarith [hmx' (K A), hmx' (K A)])
  refine ccs_add (K₃ := fun A ↦ |K A| + |K A| + |K A|) (e₃ := S.err) key1 T3 s12 s3
    (fun q ↦ ?_) (fun A ↦ ?_)
  · show (atPoint (phiCore (Is N) S.φ₁ F) q + atPoint (k := 3) (TauCeti.mextDeriv (S.Γ F)) q +
      atPoint (S.D F) q : Alt 3) - atPoint (phiProd (Is N).P (Is N).AH) q = _
    show _ = (_ - _ + _) + _
    abel
  · have h1 := hmx' (|K A| + |K A|)
    have h2 : |(|K A| + |K A|)| = |K A| + |K A| := abs_of_nonneg (by positivity)
    rw [h2] at h1
    have h3 := hmx' (|K A|)
    have h4 : |(|K A|)| = |K A| := abs_abs _
    rw [h4] at h3
    nlinarith

end Approx
end EinsteinSmallDiameter
