import EinsteinSmallDiameter.Existence.PackageSplit1AuxC1
import EinsteinSmallDiameter.Existence.PackageSplit1AuxP

/-!
# Helpers of `PackageSplit1.lean`: `‖τ₀ d(Θ'η)‖_{C^{0,α}_{δ;1}} ≤ C‖η‖_X`

Chartwise: second component of `chartReading_dT_natural`, then `gh_chartD`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory Metric Set

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

/-- chart-level identity: the scaled reading of `-τ₀ d(Θ'ζ)`. -/
theorem gh_dTheta_reading (G : G2Datum) {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas G c₀ C₀ α)
    (ζ : TauCeti.RoughForm 𝓘₇ G.M ℝ 3) (hζ : TauCeti.IsSmoothForm 𝓘₇ 1 ζ) (x : G.M) :
    ∀ p ∈ ball (0 : E7) c₀, A.scaledReading (-G.τ₀ • G.dThetaPrime ζ) x p =
      (-G.τ₀ * (G.ρ x)⁻¹) • extDeriv (fun q : E7 => (fderiv ℝ Theta (A.scaledReading G.φ x q)
          (A.scaledReading ζ x q) : Alt 4)) p := by
  intro p hp
  have h := congrArg (fun t => t.2.1) (chartReading_dT_natural G A ζ hζ x p hp)
  simp only [Prod.fst_sub, Prod.snd_sub, sub_zero] at h
  have hd : (dTComponents (M := E7) (fun q => (G.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) G.φ q)
      (fun q => (G.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) ζ q) p).2.1 =
      extDeriv (fun q : E7 => (fderiv ℝ Theta (A.scaledReading G.φ x q)
          (A.scaledReading ζ x q) : Alt 4)) p :=
    TauCeti.mextDeriv_eq_extDeriv (fun q => (fderiv ℝ Theta ((G.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) G.φ q)
      ((G.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) ζ q) : Alt 4)) p
  show (G.ρ x)⁻¹ ^ 5 • chartReading (A.chart x) (-G.τ₀ • G.dThetaPrime ζ) p = _
  rw [chartReading_smul]
  have e5 : (G.ρ x)⁻¹ ^ 5 • chartReading (A.chart x) (G.dThetaPrime ζ) p =
      (G.ρ x)⁻¹ • ((G.ρ x)⁻¹ ^ 4 • chartReading (A.chart x) (G.dThetaPrime ζ) p) := by
    rw [smul_smul]; congr 1; ring
  rw [smul_comm, e5]
  rw [h, hd, smul_smul]

theorem gh_dThetaP_wnorm (H : L2Hyps D α δ) (i : ℕ) (S : Spaces (D i) (H.G.atlas i) δ (H.κ i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : S.X,
      (H.G.atlas i).weightedNorm 0 δ 1 (-(D i).τ₀ • (D i).dThetaPrime (S.toForm η)) ≠ ⊤ ∧
      ((H.G.atlas i).weightedNorm 0 δ 1 (-(D i).τ₀ • (D i).dThetaPrime (S.toForm η))).toReal ≤
        C * ‖η‖ := by
  obtain ⟨K, hK0, hKe⟩ := gh_chartD (c₀ := H.G.c₀) (C₀ := H.G.C₀) (α := α) H.G.c₀_pos
    H.G.c₀_lt_one.le H.hα1.le
  set Cc : ℝ := |(D i).τ₀| * K with hCc
  have hCc0 : 0 ≤ Cc := by positivity
  refine ⟨Cc, hCc0, fun η => ?_⟩
  have hζ : TauCeti.IsSmoothForm 𝓘₇ 1 (S.toForm η) := S.c1X η
  have key : ∀ x, ScaleAtlas.weight (D i) δ 1 x *
      holderENormOn 0 α (ball (0 : E7) H.G.c₀)
        ((H.G.atlas i).scaledReading (-(D i).τ₀ • (D i).dThetaPrime (S.toForm η)) x) ≤
        ENNReal.ofReal Cc * (H.G.atlas i).weightedNorm 1 δ 0 (S.toForm η) := by
    intro x
    have hρ := (D i).ρ_pos x
    set E : E7 → Alt 5 := fun p => extDeriv (fun q : E7 => (fderiv ℝ Theta
      ((H.G.atlas i).scaledReading (D i).φ x q) ((H.G.atlas i).scaledReading (S.toForm η) x q) : Alt 4)) p
      with hE
    have hcong : holderENormOn 0 α (ball (0 : E7) H.G.c₀)
        ((H.G.atlas i).scaledReading (-(D i).τ₀ • (D i).dThetaPrime (S.toForm η)) x) =
        holderENormOn 0 α (ball (0 : E7) H.G.c₀) ((-(D i).τ₀ * ((D i).ρ x)⁻¹) • E) :=
      gh_h0_congr α _ (fun p hp => gh_dTheta_reading (D i) (H.G.atlas i) (S.toForm η) hζ x p hp)
    have hsm := holderENormOn_smul_of 0 α (ball (0 : E7) H.G.c₀) (-(D i).τ₀ * ((D i).ρ x)⁻¹) E
      (fun j hj y _ => iteratedFDeriv_zero_smul _ _ j hj y (mem_univ y))
    have hadm := scaledReading_phi_admissible (D i) (H.G.atlas i) x
    have hc1 : ContDiffOn ℝ 1 (fun p : E7 => (H.G.atlas i).scaledReading (S.toForm η) x p)
        (ball 0 H.G.c₀) :=
      ((H.G.atlas i).contDiff_scaledReading (S.toForm η) hζ x).contDiffOn
    have hEb := hKe ((H.G.atlas i).scaledReading (D i).φ x) ((H.G.atlas i).scaledReading (S.toForm η) x)
      hadm hc1
    have hwt : (H.G.atlas i).weightedNorm 1 δ 0 (S.toForm η) ≥ ScaleAtlas.weight (D i) δ 0 x *
        holderENormOn 1 α (ball (0 : E7) H.G.c₀) ((H.G.atlas i).scaledReading (S.toForm η) x) := by
      rw [ScaleAtlas.weightedNorm_eq]
      exact le_iSup (fun x => ScaleAtlas.weight (D i) δ 0 x *
        holderENormOn 1 α (ball (0 : E7) H.G.c₀) ((H.G.atlas i).scaledReading (S.toForm η) x)) x
    have hw : 0 < (D i).w δ x := Real.rpow_pos_of_pos (div_pos hρ (by
      have hLb : 0 < (D i).Lb := (D i).gs_pos.trans ((D i).gs_lt.trans (D i).LT_lt)
      exact hLb)) _
    have hw1 : ScaleAtlas.weight (D i) δ 1 x =
        ENNReal.ofReal ((D i).w δ x)⁻¹ * ENNReal.ofReal ((D i).ρ x) := by
      unfold ScaleAtlas.weight
      rw [Real.rpow_one, ENNReal.ofReal_mul (inv_nonneg.2 hw.le)]
    have hw0 : ScaleAtlas.weight (D i) δ 0 x = ENNReal.ofReal ((D i).w δ x)⁻¹ := by
      unfold ScaleAtlas.weight
      rw [Real.rpow_zero, mul_one]
    have hn : ‖-(D i).τ₀ * ((D i).ρ x)⁻¹‖ₑ = ENNReal.ofReal (|(D i).τ₀| * ((D i).ρ x)⁻¹) := by
      rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (inv_pos.2 hρ)]
    have hρρ : ENNReal.ofReal ((D i).ρ x) * ENNReal.ofReal (|(D i).τ₀| * ((D i).ρ x)⁻¹) =
        ENNReal.ofReal |(D i).τ₀| := by
      rw [← ENNReal.ofReal_mul hρ.le]; congr 1; field_simp
    rw [hcong, hsm, hw1, hn]
    calc ENNReal.ofReal ((D i).w δ x)⁻¹ * ENNReal.ofReal ((D i).ρ x) *
          (ENNReal.ofReal (|(D i).τ₀| * ((D i).ρ x)⁻¹) * holderENormOn 0 α (ball (0 : E7) H.G.c₀) E)
        = ENNReal.ofReal ((D i).w δ x)⁻¹ * (ENNReal.ofReal |(D i).τ₀| *
            holderENormOn 0 α (ball (0 : E7) H.G.c₀) E) := by
          rw [← hρρ]; ring
      _ ≤ ENNReal.ofReal ((D i).w δ x)⁻¹ * (ENNReal.ofReal |(D i).τ₀| * (ENNReal.ofReal K *
            holderENormOn 1 α (ball (0 : E7) H.G.c₀)
              (fun p : E7 => (H.G.atlas i).scaledReading (S.toForm η) x p))) := by
          gcongr
          exact hEb
      _ = ENNReal.ofReal Cc * (ScaleAtlas.weight (D i) δ 0 x *
            holderENormOn 1 α (ball (0 : E7) H.G.c₀) ((H.G.atlas i).scaledReading (S.toForm η) x)) := by
          rw [hw0, hCc, ENNReal.ofReal_mul (abs_nonneg _)]; ring
      _ ≤ _ := by gcongr
  have hbound : (H.G.atlas i).weightedNorm 0 δ 1 (-(D i).τ₀ • (D i).dThetaPrime (S.toForm η)) ≤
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
