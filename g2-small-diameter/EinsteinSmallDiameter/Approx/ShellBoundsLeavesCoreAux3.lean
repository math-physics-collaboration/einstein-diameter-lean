import EinsteinSmallDiameter.Approx.ShellBoundsLeavesCoreAux2
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesLoc
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesLocAux6
import EinsteinSmallDiameter.Approx.ShellBoundsAux2
import EinsteinSmallDiameter.Approx.BulkTorsionAssembly

/-!
# Helpers 3: scale facts and the UNIFORM forms of `sblo_loc_smul`, `sblo_loc_dsmul`

`sblo_loc_smul`/`sblo_loc_dsmul` conclude `∃ K'` for a FIXED construction input `I`, so `K'` may depend on `N`; the
lemmas `sblk_close3`, `sblk_torsion3` need one `K_c` for the whole family. The two statements below are the uniform
forms (`K'` is a function of `(j, k, K_g, K_d, K_f, c)` only, the constant of the Leibniz estimate).
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

/-- **UNIFORM `sblo_loc_smul` (statement defect of `sblo_loc_smul`: `K'` there may depend on `I`).** -/
theorem sblkx_loc_smul_u :
    ∃ Kmap : ℕ → ℕ → (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ, (∀ j k Kg Kf c A, 0 ≤ Kmap j k Kg Kf c A) ∧
      ∀ (I : ConstructionInput) {Kg Kf c : ℝ → ℝ} {lo lo' hi : ℝ} {k : ℕ}
        (g : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ k) (f : CoreCover I.P I.AH → ℝ) (j : ℕ) (hj : j ≤ 3)
        {e : ℝ} (he : 0 ≤ e) (hgs : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ g) (hfs : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, ℝ) ∞ f)
        (hg : CoreChartSmall I Kg lo' hi g j e)
        (hsupp : ∀ q : CoreCover I.P I.AH, I.P.gs * I.AH.r q.1.2 < lo → f q = 0) (hc : ∀ A, 0 < c A)
        (hmargin : ∀ (Φ : E7 → CoreCover I.P I.AH) (s A : ℝ), CoreAdmB I 0 hi Φ s A → ∀ p ∈ ball (0 : E7) 1,
          lo ≤ I.P.gs * I.AH.r (Φ p).1.2 → ∀ p' ∈ ball (0 : E7) 1, ‖p' - p‖ < c A →
          lo' ≤ I.P.gs * I.AH.r (Φ p').1.2)
        (hf : ∀ (Φ : E7 → CoreCover I.P I.AH) (s A : ℝ), CoreAdmB I 0 hi Φ s A → ∀ p ∈ ball (0 : E7) 1,
          ∀ m ≤ j, ‖iteratedFDeriv ℝ m (fun v ↦ f (Φ v)) p‖ ≤ Kf A),
        CoreChartSmall I (Kmap j k Kg Kf c) 0 hi (fun q ↦ f q • g q) j e := by
  exact sblo_loc_smul_u

/-- **UNIFORM `sblo_loc_dsmul`** with the scale hypothesis `max g_s hi ≤ 2 ℓ` (Λ = 2), from `sblo_loc_dsmul_u'`. -/
theorem sblkx_loc_dsmul_u :
    ∃ Kmap : ℕ → ℕ → (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ, (∀ j k Kg Kd Kf c A, 0 ≤ Kmap j k Kg Kd Kf c A) ∧
      ∀ (I : ConstructionInput) {Kg Kd Kf c : ℝ → ℝ} {lo lo' hi ℓ : ℝ} {k : ℕ}
        (hΛ : max I.P.gs hi ≤ 2 * ℓ)
        (Γ : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ k) (f : CoreCover I.P I.AH → ℝ) (j : ℕ) (hj : j ≤ 3)
        {e : ℝ} (he : 0 ≤ e) (hℓ : 0 < ℓ) (hΓs : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ Γ)
        (hfs : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, ℝ) ∞ f)
        (hΓ : CoreChartSmall I Kg lo' hi Γ j (ℓ * e))
        (hdΓ : CoreChartSmall I Kd lo' hi (fun q ↦ atPoint (k := k + 1) (TauCeti.mextDeriv Γ) q) j e)
        (hsupp : ∀ q : CoreCover I.P I.AH, I.P.gs * I.AH.r q.1.2 < lo → f q = 0) (hc : ∀ A, 0 < c A)
        (hmargin : ∀ (Φ : E7 → CoreCover I.P I.AH) (s A : ℝ), CoreAdmB I 0 hi Φ s A → ∀ p ∈ ball (0 : E7) 1,
          lo ≤ I.P.gs * I.AH.r (Φ p).1.2 → ∀ p' ∈ ball (0 : E7) 1, ‖p' - p‖ < c A →
          lo' ≤ I.P.gs * I.AH.r (Φ p').1.2)
        (hf : ∀ (Φ : E7 → CoreCover I.P I.AH) (s A : ℝ), CoreAdmB I 0 hi Φ s A → ∀ p ∈ ball (0 : E7) 1,
          ‖f (Φ p)‖ ≤ Kf A ∧ ∀ m : ℕ, 1 ≤ m → m ≤ j + 1 →
            ‖iteratedFDeriv ℝ m (fun v ↦ f (Φ v)) p‖ ≤ Kf A * (s / ℓ)),
        CoreChartSmall I (Kmap j k Kg Kd Kf c) 0 hi
          (fun q ↦ atPoint (k := k + 1) (TauCeti.mextDeriv (fun q' : CoreCover I.P I.AH ↦ f q' • Γ q')) q) j e := by
  obtain ⟨Km, hKm, h⟩ := sblo_loc_dsmul_u'
  exact ⟨fun j k Kg Kd Kf c A ↦ Km j k Kg Kd Kf c 2 A, fun j k Kg Kd Kf c A ↦ hKm _ _ _ _ _ _ _ _,
    fun I {Kg Kd Kf c lo lo' hi ℓ k} hΛ Γ f j hj {e} he hℓ hΓs hfs hΓ hdΓ hsupp hc hmargin hf ↦
      h I 2 hΛ Γ f j hj he hℓ hΓs hfs hΓ hdΓ hsupp hc hmargin hf⟩

/-- `|τ₀| r_c ≤ 1` along the family (`= (L_T/L₂)²/8`). -/
theorem sblkx_tau_rc_le {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (N : ℕ) :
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

/-- `s ≤ 2 r_c` in a `CoreAdmB` chart of the region `[0, 2r_c]`, once `g_s ≤ r_c`. -/
theorem sblkx_s_le {I : ConstructionInput} (hgs : I.P.gs ≤ Scales.rc I.P) {Φ : E7 → CoreCover I.P I.AH} {s A : ℝ}
    (h : CoreAdmB I 0 (2 * Scales.rc I.P) Φ s A) : s ≤ 2 * Scales.rc I.P := by
  obtain ⟨-, -, h2, -⟩ := h
  have := h2 0 (Metric.mem_ball_self one_pos)
  have hrc := sr_rc_pos I
  rcases le_max_iff.1 this.2.2 with h | h <;> linarith [this.2.1]

end Approx
end EinsteinSmallDiameter
