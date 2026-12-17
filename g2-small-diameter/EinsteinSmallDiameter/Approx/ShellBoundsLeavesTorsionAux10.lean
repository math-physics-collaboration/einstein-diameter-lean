import EinsteinSmallDiameter.Approx.ShellBoundsLeavesTorsionAux7
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesTorsionAux9
import EinsteinSmallDiameter.Approx.BulkTorsionAssembly
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesLocAux4

/-!
# Pointwise closeness of `ω_F` to `φ_prod` and readings (helpers of `sblt_torsion_band`)
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil BulkTorsion

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem sbltB_E_smooth {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) {K : ℝ → ℝ} (N : ℕ)
    (S : ShellData (Is N) K) (F : Fam) :
    TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞
      (fun q ↦ (atPoint (omegaOf S F) q - atPoint (phiProd (Is N).P (Is N).AH) q : Alt 3)) := by
  have h1 : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (phiCore (Is N) S.φ₁ F) :=
    phiCore_smooth (Is N) F S.φ₁ S.φ₁_smooth (phiProd_smooth _ _) (aCore_smooth hI N F)
  have h2 : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞
      (fun q ↦ atPoint (k := 3) (TauCeti.mextDeriv (S.Γ F)) q) :=
    TauCeti.isSmoothForm_mextDeriv (p := ∞) (S.Γ_smooth F) (by simp)
  have h3 : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (fun q ↦ (atPoint (S.D F) q : Alt 3)) := S.D_smooth F
  have := ((h1.add h2).add h3).add (phiProd_smooth (Is N).P (Is N).AH).neg
  have e : (fun q ↦ (atPoint (omegaOf S F) q - atPoint (phiProd (Is N).P (Is N).AH) q : Alt 3)) =
      (fun q ↦ (atPoint (phiCore (Is N) S.φ₁ F) q + atPoint (k := 3) (TauCeti.mextDeriv (S.Γ F)) q +
        atPoint (S.D F) q + -(atPoint (phiProd (Is N).P (Is N).AH) q) : Alt 3)) := by
    funext q
    show (atPoint (phiCore (Is N) S.φ₁ F) q + atPoint (k := 3) (TauCeti.mextDeriv (S.Γ F)) q +
      atPoint (S.D F) q : Alt 3) - atPoint (phiProd (Is N).P (Is N).AH) q = _
    exact sub_eq_add_neg _ _
  rw [e]; exact this

/-- `g_s r_Y < 2 r_c` on `CoreCover` (`r₁ = L_T/4`). -/
theorem sbltB_level_lt {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (N : ℕ) (q : CoreCover (Is N).P (Is N).AH) :
    (Is N).P.gs * (Is N).AH.r q.1.2 < 2 * Scales.rc (Is N).P := by
  have h1 : (Is N).P.gs * (Is N).AH.r q.1.2 < (Is N).P.r1 := q.2
  have h2 := hI.r1_eq N
  unfold Scales.rc
  linarith

/-- Pointwise closeness (from `sblo_pointwise`): for large `N`, `|ω_F − φ_prod|_{φ_prod}(q) ≤ δ` at every `q` of the band. -/
theorem sbltB_close {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hY : ∀ N, (Is N).AH = (Is 0).AH)
    (K : ℝ → ℝ) (C : ℝ) (hC : 1 ≤ C) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ N → ∀ S : ShellData (Is N) K,
      S.err = C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) → ShellLow S → ∀ F : Fam,
      ∀ q : CoreCover (Is N).P (Is N).AH, 7 * Scales.rc (Is N).P / 8 ≤ (Is N).P.gs * (Is N).AH.r q.1.2 →
        formNorm (atPoint (phiProd (Is N).P (Is N).AH) q)
          (atPoint (omegaOf S F) q - atPoint (phiProd (Is N).P (Is N).AH) q) ≤ δ := by
  obtain ⟨KE, hKE0, hKE⟩ := sbltB_E_small hI K C hC
  obtain ⟨A₀, C₀, Np, hC₀, hp⟩ := sblo_pointwise' hI hY
  set M : ℝ := C₀ * KE A₀ with hM
  have hM0 : 0 ≤ M := mul_nonneg hC₀ (hKE0 A₀)
  have hC0 : 0 < C := by linarith
  obtain ⟨Ne, hε⟩ := bt_eps_small hI (δ / ((M + 1) * C)) (by positivity)
  refine ⟨max Np Ne, fun N hN S hS hL F q hq => ?_⟩
  have hNp : Np ≤ N := (le_max_left _ _).trans hN
  have hNe : Ne ≤ N := (le_max_right _ _).trans hN
  have hrc := sr_rc_pos (Is N)
  have herr0' : 0 ≤ S.err := by
    rw [hS, mul_assoc]; exact mul_nonneg (by linarith) (fam_epsLog_nonneg hI N)
  have h1 := hp N hNp (K := KE) (lo := 3 * Scales.rc (Is N).P / 4) (hi := 2 * Scales.rc (Is N).P) (k := 3)
    (fun q ↦ (atPoint (omegaOf S F) q - atPoint (phiProd (Is N).P (Is N).AH) q : Alt 3)) (j := 3) (e := S.err)
    hKE0 herr0' le_rfl (sbltB_E_smooth hI N S F) (hKE N S hS hL F) q (by linarith) (sbltB_level_lt hI N q)
  refine h1.trans ?_
  obtain ⟨hε0, hε3, hεδ⟩ := hε N hNe
  have hS' : S.err = C * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) := by rw [hS]; ring
  have herr : S.err ≤ δ / (M + 1) := by
    rw [hS']
    calc C * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) ≤ C * (δ / ((M + 1) * C)) :=
          mul_le_mul_of_nonneg_left hεδ hC0.le
      _ = δ / (M + 1) := by field_simp
  have herr0 : 0 ≤ S.err := by
    rw [hS']; exact mul_nonneg hC0.le (mul_nonneg hε0.le (Real.log_nonneg (by
      rw [le_div_iff₀ hε0]; linarith)))
  calc C₀ * (KE A₀ * S.err) = M * S.err := by rw [hM]; ring
    _ ≤ M * (δ / (M + 1)) := mul_le_mul_of_nonneg_left herr hM0
    _ ≤ δ := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith

end Approx
end EinsteinSmallDiameter
