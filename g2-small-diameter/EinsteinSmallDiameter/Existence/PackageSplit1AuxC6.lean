import EinsteinSmallDiameter.Existence.PackageSplit1AuxC5
import EinsteinSmallDiameter.Existence.PackageSplit1AuxC3
import EinsteinSmallDiameter.Existence.PackageSplit1AuxP

/-!
# Helpers of `PackageSplit1.lean`: `‖μ_φ(V,u)‖_{C^{0,α}_{δ;1}} ≤ C_μ‖(V,u)‖`

Chartwise: `gh_mu_reading` (`ρ⁻⁴Φ^*μ = ρ⁻¹ dẼ`), then `gh_chartE`; the constant `K(c₀, C₀)` is uniform.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory Metric Set

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

theorem gh_mu_wnorm (H : L2Hyps D α δ) : ∃ Cμ : ℝ, 0 ≤ Cμ ∧ ∀ i,
    ∀ (S : Spaces (D i) (H.G.atlas i) δ (H.κ i)) (v : S.V),
      (H.G.atlas i).weightedNorm 0 δ 1 (muGen (D i).φ (S.toVF v) (S.toFn v)) ≠ ⊤ ∧
      ((H.G.atlas i).weightedNorm 0 δ 1 (muGen (D i).φ (S.toVF v) (S.toFn v))).toReal ≤
        Cμ * ‖v‖ := by
  obtain ⟨K, hK0, hKe⟩ := gh_chartE (c₀ := H.G.c₀) (C₀ := H.G.C₀) (α := α) H.G.c₀_pos
    H.G.c₀_lt_one.le H.hα1.le
  refine ⟨K, hK0, fun i S v => ?_⟩
  have hV : TauCeti.IsSmoothForm 𝓘₇ 1 (flatφ (D i).φ (S.toVF v)) := (S.c1V v).1
  have hu : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) 1 (S.toFn v) := (S.c1V v).2
  have hf : TauCeti.IsSmoothForm 𝓘₇ 1 (TauCeti.RoughForm.ofFunction 𝓘₇ (S.toFn v)) :=
    TauCeti.isSmoothForm_ofFunction_iff.mpr hu
  set N1 := (H.G.atlas i).weightedNorm 1 δ 0 (flatφ (D i).φ (S.toVF v)) with hN1
  set N2 := (H.G.atlas i).weightedNorm 1 δ 0 (TauCeti.RoughForm.ofFunction 𝓘₇ (S.toFn v)) with hN2
  have key : ∀ x, ScaleAtlas.weight (D i) δ 1 x *
      holderENormOn 0 α (ball (0 : E7) H.G.c₀)
        ((H.G.atlas i).scaledReading (muGen (D i).φ (S.toVF v) (S.toFn v)) x) ≤
        ENNReal.ofReal K * (N1 + N2) := by
    intro x
    have hρ := (D i).ρ_pos x
    set E : E7 → Alt 4 := fun p => extDeriv (fun q : E7 => pcnE1 ((H.G.atlas i).scaledReading (D i).φ x q)
        ((H.G.atlas i).scaledReading (flatφ (D i).φ (S.toVF v)) x q) +
      (chartReading ((H.G.atlas i).chart x) (TauCeti.RoughForm.ofFunction 𝓘₇ (S.toFn v)) q ![]) •
        (H.G.atlas i).scaledReading (D i).φ x q) p with hE
    have hcong : holderENormOn 0 α (ball (0 : E7) H.G.c₀)
        ((H.G.atlas i).scaledReading (muGen (D i).φ (S.toVF v) (S.toFn v)) x) =
        holderENormOn 0 α (ball (0 : E7) H.G.c₀) (((D i).ρ x)⁻¹ • E) :=
      gh_h0_congr α _ (fun p hp => gh_mu_reading (D i) (H.G.atlas i) (S.toVF v) (S.toFn v) hV hu x p hp)
    have hsm := holderENormOn_smul_of 0 α (ball (0 : E7) H.G.c₀) (((D i).ρ x)⁻¹) E
      (fun j hj y _ => iteratedFDeriv_zero_smul _ _ j hj y (mem_univ y))
    have hadm := scaledReading_phi_admissible (D i) (H.G.atlas i) x
    have hv1 : ContDiffOn ℝ 1 (fun p : E7 => (H.G.atlas i).scaledReading (flatφ (D i).φ (S.toVF v)) x p)
        (ball 0 H.G.c₀) :=
      ((H.G.atlas i).contDiff_scaledReading _ hV x).contDiffOn
    have hf0 : (H.G.atlas i).scaledReading (TauCeti.RoughForm.ofFunction 𝓘₇ (S.toFn v)) x =
        chartReading ((H.G.atlas i).chart x) (TauCeti.RoughForm.ofFunction 𝓘₇ (S.toFn v)) := by
      funext q
      simp [ScaleAtlas.scaledReading]
    have hf1 : ContDiffOn ℝ 1 (fun p : E7 => chartReading ((H.G.atlas i).chart x)
        (TauCeti.RoughForm.ofFunction 𝓘₇ (S.toFn v)) p) (ball 0 H.G.c₀) := by
      have := ((H.G.atlas i).contDiff_scaledReading _ hf x).contDiffOn (s := ball 0 H.G.c₀)
      rwa [hf0] at this
    have hEb := hKe ((H.G.atlas i).scaledReading (D i).φ x)
      (fun p => (H.G.atlas i).scaledReading (flatφ (D i).φ (S.toVF v)) x p)
      (fun p => chartReading ((H.G.atlas i).chart x) (TauCeti.RoughForm.ofFunction 𝓘₇ (S.toFn v)) p)
      hadm hv1 hf1
    have hw1' : ScaleAtlas.weight (D i) δ 0 x * holderENormOn 1 α (ball (0 : E7) H.G.c₀)
        ((H.G.atlas i).scaledReading (flatφ (D i).φ (S.toVF v)) x) ≤ N1 := by
      rw [hN1, ScaleAtlas.weightedNorm_eq]
      exact le_iSup (fun x => ScaleAtlas.weight (D i) δ 0 x *
        holderENormOn 1 α (ball (0 : E7) H.G.c₀)
          ((H.G.atlas i).scaledReading (flatφ (D i).φ (S.toVF v)) x)) x
    have hw2' : ScaleAtlas.weight (D i) δ 0 x * holderENormOn 1 α (ball (0 : E7) H.G.c₀)
        (chartReading ((H.G.atlas i).chart x) (TauCeti.RoughForm.ofFunction 𝓘₇ (S.toFn v))) ≤ N2 := by
      rw [hN2, ScaleAtlas.weightedNorm_eq, ← hf0]
      exact le_iSup (fun x => ScaleAtlas.weight (D i) δ 0 x *
        holderENormOn 1 α (ball (0 : E7) H.G.c₀)
          ((H.G.atlas i).scaledReading (TauCeti.RoughForm.ofFunction 𝓘₇ (S.toFn v)) x)) x
    have hLb : 0 < (D i).Lb := (D i).gs_pos.trans ((D i).gs_lt.trans (D i).LT_lt)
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
    calc ENNReal.ofReal ((D i).w δ x)⁻¹ * ENNReal.ofReal ((D i).ρ x) *
          (ENNReal.ofReal ((D i).ρ x)⁻¹ * holderENormOn 0 α (ball (0 : E7) H.G.c₀) E)
        = ENNReal.ofReal ((D i).w δ x)⁻¹ * holderENormOn 0 α (ball (0 : E7) H.G.c₀) E := by
          rw [mul_assoc, ← mul_assoc (ENNReal.ofReal ((D i).ρ x)), ← ENNReal.ofReal_mul hρ.le,
            mul_inv_cancel₀ hρ.ne', ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal ((D i).w δ x)⁻¹ * (ENNReal.ofReal K *
            (holderENormOn 1 α (ball (0 : E7) H.G.c₀)
              (fun p => (H.G.atlas i).scaledReading (flatφ (D i).φ (S.toVF v)) x p) +
             holderENormOn 1 α (ball (0 : E7) H.G.c₀)
              (fun p => chartReading ((H.G.atlas i).chart x) (TauCeti.RoughForm.ofFunction 𝓘₇ (S.toFn v)) p))) := by
          gcongr
          exact hEb
      _ = ENNReal.ofReal K * (ScaleAtlas.weight (D i) δ 0 x * holderENormOn 1 α (ball (0 : E7) H.G.c₀)
              ((H.G.atlas i).scaledReading (flatφ (D i).φ (S.toVF v)) x) +
            ScaleAtlas.weight (D i) δ 0 x * holderENormOn 1 α (ball (0 : E7) H.G.c₀)
              (chartReading ((H.G.atlas i).chart x) (TauCeti.RoughForm.ofFunction 𝓘₇ (S.toFn v)))) := by
          rw [hw0]; ring
      _ ≤ _ := by gcongr
  have hbound : (H.G.atlas i).weightedNorm 0 δ 1 (muGen (D i).φ (S.toVF v) (S.toFn v)) ≤
      ENNReal.ofReal K * (N1 + N2) := by
    rw [ScaleAtlas.weightedNorm_eq]
    exact iSup_le key
  have hfin := S.finV v
  have hne := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := K)) (ENNReal.add_ne_top.2 hfin)
  refine ⟨ne_top_of_le_ne_top hne hbound, ?_⟩
  have h := ENNReal.toReal_mono hne hbound
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK0] at h
  rw [S.normV v]
  exact h

end Existence
end EinsteinSmallDiameter
