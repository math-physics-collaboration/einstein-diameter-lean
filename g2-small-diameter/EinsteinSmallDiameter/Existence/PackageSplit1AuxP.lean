import EinsteinSmallDiameter.Existence.PackageSplit1AuxE
import EinsteinSmallDiameter.Existence.PackageSplit1AuxW
import EinsteinSmallDiameter.Existence.ChartSystem
import EinsteinSmallDiameter.Existence.BlowupHyps

/-!
# Helpers of `PackageSplit1.lean`: `‖P_φ η‖_{C^{0,α}_{δ;1}} ≤ C‖η‖_X`

Chartwise: `chartReading_dT_natural` gives `ρ⁻³Φ^*Pη = dũ - τ₀ρ DΘ(φ̃)ũ`; `gh_chartP` bounds the Hölder norm
on the ball by `K(1+|τ₀ρ|)‖ũ‖_{C^{1,α}}`; `ρ ≤ L_b` makes the constant member-dependent.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory Metric Set

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

/-- chart-level identity: the scaled reading of `P ζ`. -/
theorem gh_P_reading (G : G2Datum) {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas G c₀ C₀ α)
    (ζ : TauCeti.RoughForm 𝓘₇ G.M ℝ 3) (hζ : TauCeti.IsSmoothForm 𝓘₇ 1 ζ) (x : G.M) :
    ∀ p ∈ ball (0 : E7) c₀, A.scaledReading (G.P ζ) x p =
      (G.ρ x)⁻¹ • (extDeriv (fun q : E7 => A.scaledReading ζ x q) p -
        (G.τ₀ * G.ρ x) • (fderiv ℝ Theta (A.scaledReading G.φ x p)
          (A.scaledReading ζ x p) : Alt 4)) := by
  intro p hp
  have h := congrArg Prod.fst (chartReading_dT_natural G A ζ hζ x p hp)
  have e4 : (G.ρ x)⁻¹ ^ 4 • chartReading (A.chart x) (G.P ζ) p =
      (G.ρ x)⁻¹ • ((G.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) (G.P ζ) p) := by
    rw [smul_smul]; congr 1; ring
  have hd : (dTComponents (M := E7) (fun q => (G.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) G.φ q)
      (fun q => (G.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) ζ q) p).1 =
      extDeriv (fun q : E7 => A.scaledReading ζ x q) p :=
    TauCeti.mextDeriv_eq_extDeriv (fun q => (G.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) ζ q) p
  show (G.ρ x)⁻¹ ^ 4 • chartReading (A.chart x) (G.P ζ) p = _
  rw [e4]
  simp only [Prod.fst_sub] at h
  rw [h, hd]
  rfl

theorem gh_P_wnorm (H : L2Hyps D α δ) (i : ℕ) (S : Spaces (D i) (H.G.atlas i) δ (H.κ i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : S.X, (H.G.atlas i).weightedNorm 0 δ 1 ((D i).P (S.toForm η)) ≠ ⊤ ∧
      ((H.G.atlas i).weightedNorm 0 δ 1 ((D i).P (S.toForm η))).toReal ≤ C * ‖η‖ := by
  obtain ⟨K, hK0, hKe⟩ := gh_chartP (c₀ := H.G.c₀) (C₀ := H.G.C₀) (α := α) H.G.c₀_lt_one.le
    H.hα1.le
  have hLb : 0 < (D i).Lb := (D i).gs_pos.trans ((D i).gs_lt.trans (D i).LT_lt)
  set Cc : ℝ := K * (1 + |(D i).τ₀| * (D i).Lb) with hCc
  have hCc0 : 0 ≤ Cc := by positivity
  refine ⟨Cc, hCc0, fun η => ?_⟩
  have hζ : TauCeti.IsSmoothForm 𝓘₇ 1 (S.toForm η) := S.c1X η
  have key : ∀ x, ScaleAtlas.weight (D i) δ 1 x *
      holderENormOn 0 α (ball (0 : E7) H.G.c₀) ((H.G.atlas i).scaledReading ((D i).P (S.toForm η)) x) ≤
        ENNReal.ofReal Cc * (H.G.atlas i).weightedNorm 1 δ 0 (S.toForm η) := by
    intro x
    have hρ := (D i).ρ_pos x
    have hρL := (D i).ρ_le_Lb x
    set R : E7 → Alt 4 := fun p => extDeriv (fun q : E7 => (H.G.atlas i).scaledReading (S.toForm η) x q) p -
      ((D i).τ₀ * (D i).ρ x) • (fderiv ℝ Theta ((H.G.atlas i).scaledReading (D i).φ x p)
        ((H.G.atlas i).scaledReading (S.toForm η) x p) : Alt 4) with hR
    have hcong : holderENormOn 0 α (ball (0 : E7) H.G.c₀) ((H.G.atlas i).scaledReading ((D i).P (S.toForm η)) x) =
        holderENormOn 0 α (ball (0 : E7) H.G.c₀) (((D i).ρ x)⁻¹ • R) :=
      gh_h0_congr α _ (fun p hp => gh_P_reading (D i) (H.G.atlas i) (S.toForm η) hζ x p hp)
    have hsm := holderENormOn_smul_of 0 α (ball (0 : E7) H.G.c₀) (((D i).ρ x)⁻¹) R
      (fun j hj y _ => iteratedFDeriv_zero_smul _ _ j hj y (mem_univ y))
    have hadm := scaledReading_phi_admissible (D i) (H.G.atlas i) x
    have hc1 : ContDiffOn ℝ 1 (fun p : E7 => (H.G.atlas i).scaledReading (S.toForm η) x p) (ball 0 H.G.c₀) :=
      ((H.G.atlas i).contDiff_scaledReading (S.toForm η) hζ x).contDiffOn
    have hRb := hKe ((H.G.atlas i).scaledReading (D i).φ x) ((H.G.atlas i).scaledReading (S.toForm η) x) ((D i).τ₀ * (D i).ρ x) hadm hc1
    have hwt : (H.G.atlas i).weightedNorm 1 δ 0 (S.toForm η) ≥ ScaleAtlas.weight (D i) δ 0 x *
        holderENormOn 1 α (ball (0 : E7) H.G.c₀) ((H.G.atlas i).scaledReading (S.toForm η) x) := by
      rw [ScaleAtlas.weightedNorm_eq]
      exact le_iSup (fun x => ScaleAtlas.weight (D i) δ 0 x *
        holderENormOn 1 α (ball (0 : E7) H.G.c₀) ((H.G.atlas i).scaledReading (S.toForm η) x)) x
    have hw : 0 < (D i).w δ x := Real.rpow_pos_of_pos (div_pos hρ hLb) _
    have hw1 : ScaleAtlas.weight (D i) δ 1 x =
        ENNReal.ofReal ((D i).w δ x)⁻¹ * ENNReal.ofReal ((D i).ρ x) := by
      unfold ScaleAtlas.weight
      rw [Real.rpow_one, ENNReal.ofReal_mul (inv_nonneg.2 hw.le)]
    have hw0 : ScaleAtlas.weight (D i) δ 0 x = ENNReal.ofReal ((D i).w δ x)⁻¹ := by
      unfold ScaleAtlas.weight
      rw [Real.rpow_zero, mul_one]
    have hn : ‖((D i).ρ x)⁻¹‖ₑ = ENNReal.ofReal ((D i).ρ x)⁻¹ := by
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ)]
    rw [hcong, hsm, hw1, hn]
    have ht : K * (1 + |(D i).τ₀ * (D i).ρ x|) ≤ Cc := by
      rw [hCc, abs_mul, abs_of_pos hρ]
      have : |(D i).τ₀| * (D i).ρ x ≤ |(D i).τ₀| * (D i).Lb :=
        mul_le_mul_of_nonneg_left hρL (abs_nonneg _)
      nlinarith
    calc ENNReal.ofReal ((D i).w δ x)⁻¹ * ENNReal.ofReal ((D i).ρ x) *
          (ENNReal.ofReal ((D i).ρ x)⁻¹ * holderENormOn 0 α (ball (0 : E7) H.G.c₀) R)
        = ENNReal.ofReal ((D i).w δ x)⁻¹ * holderENormOn 0 α (ball (0 : E7) H.G.c₀) R := by
          rw [mul_assoc, ← mul_assoc (ENNReal.ofReal ((D i).ρ x)), ← ENNReal.ofReal_mul hρ.le,
            mul_inv_cancel₀ hρ.ne', ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal ((D i).w δ x)⁻¹ * (ENNReal.ofReal (K * (1 + |(D i).τ₀ * (D i).ρ x|)) *
            holderENormOn 1 α (ball (0 : E7) H.G.c₀) (fun p : E7 => (H.G.atlas i).scaledReading (S.toForm η) x p)) := by
          gcongr
          exact hRb
      _ ≤ ENNReal.ofReal ((D i).w δ x)⁻¹ * (ENNReal.ofReal Cc *
            holderENormOn 1 α (ball (0 : E7) H.G.c₀) (fun p : E7 => (H.G.atlas i).scaledReading (S.toForm η) x p)) := by
          gcongr
      _ = ENNReal.ofReal Cc * (ScaleAtlas.weight (D i) δ 0 x *
            holderENormOn 1 α (ball (0 : E7) H.G.c₀) ((H.G.atlas i).scaledReading (S.toForm η) x)) := by
          rw [hw0]; ring
      _ ≤ _ := by gcongr
  have hbound : (H.G.atlas i).weightedNorm 0 δ 1 ((D i).P (S.toForm η)) ≤
      ENNReal.ofReal Cc * (H.G.atlas i).weightedNorm 1 δ 0 (S.toForm η) := by
    rw [ScaleAtlas.weightedNorm_eq]
    exact iSup_le key
  have hfin := S.finX η
  have hne := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := Cc)) hfin
  refine ⟨ne_top_of_le_ne_top hne hbound, ?_⟩
  have h := ENNReal.toReal_mono hne hbound
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCc0] at h
  rw [S.normX η]
  exact h

end Existence
end EinsteinSmallDiameter
