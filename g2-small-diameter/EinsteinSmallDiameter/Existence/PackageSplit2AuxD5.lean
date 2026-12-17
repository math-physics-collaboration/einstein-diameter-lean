import EinsteinSmallDiameter.Existence.PackageSplit2AuxD4
import EinsteinSmallDiameter.Existence.PackageSplit1AuxC6

/-!
# Helpers of `PackageSplit2.lean`: `‖ι(ψ - ψ̃) ∧ μ‖_{C^{0,α}_{δ;1}} ≤ C W_δ ‖η‖ ‖v‖`

`hd_diracDiff_wnorm` is the content of `diracDiff_bound`, stated for the explicit pointwise form
`y ↦ ddP (φ y) (η y) (μ y)` (which is `diracDiff φ η μ` by `rfl`; `diracDiff` is defined in
`PackageSplit2.lean`, which imports this file).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory Metric Set

namespace EinsteinSmallDiameter
namespace Existence
open G2

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

theorem hd_w_le (G : G2Datum) {δ : ℝ} (hδ : δ ≤ 0) (x : G.M) :
    G.w δ x ≤ (G.Lb / G.gs) ^ |δ| := by
  have hLb : 0 < G.Lb := G.gs_pos.trans (G.gs_lt.trans G.LT_lt)
  unfold G2Datum.w
  have h1 : G.gs / G.Lb ≤ G.ρ x / G.Lb := div_le_div_of_nonneg_right (G.gs_le_ρ x) hLb.le
  have h2 := Real.rpow_le_rpow_of_nonpos (div_pos G.gs_pos hLb) h1 hδ
  refine h2.trans (le_of_eq ?_)
  rw [abs_of_nonpos hδ, Real.rpow_neg (div_pos hLb G.gs_pos).le, ← Real.inv_rpow (div_pos hLb G.gs_pos).le, inv_div]

theorem hd_diracDiff_wnorm (H : L2Hyps D α δ) : ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ Cθ : ℝ, ∀ i,
    ∀ (S : Spaces (D i) (H.G.atlas i) δ (H.κ i)) (r : ℝ),
      r ≤ r₀ / ((D i).Lb / (D i).gs) ^ |δ| → ∀ (η : S.X) (v : S.V), ‖η‖ ≤ r →
        ((H.G.atlas i).weightedNorm 0 δ 1 (fun y => ddP (atPoint (k := 3) (D i).φ y)
          (atPoint (k := 3) (S.toForm η) y)
          (atPoint (k := 4) (muGen (D i).φ (S.toVF v) (S.toFn v)) y))).toReal ≤
          Cθ * ((D i).Lb / (D i).gs) ^ |δ| * r * ‖v‖ := by
  obtain ⟨Cμ, hCμ0, hμ⟩ := gh_mu_wnorm H
  obtain ⟨r₂, hr₂, K, hK0, hKe⟩ := hd_chartDD (c₀ := H.G.c₀) (C₀ := H.G.C₀) (α := α)
    H.G.c₀_lt_one.le H.hα1.le
  refine ⟨r₂ / 2, by positivity, 2 * K * Cμ, fun i S r hr η v hη => ?_⟩
  set W : ℝ := ((D i).Lb / (D i).gs) ^ |δ| with hW
  have hLb : 0 < (D i).Lb := (D i).gs_pos.trans ((D i).gs_lt.trans (D i).LT_lt)
  have hWpos : 0 < W := Real.rpow_pos_of_pos (div_pos hLb (D i).gs_pos) _
  have hη0 : 0 ≤ ‖η‖ := norm_nonneg _
  have hr0 : 0 ≤ r := hη0.trans hη
  have h2Wr : 2 * W * r ≤ r₂ := by
    have := (le_div_iff₀ hWpos).1 hr
    linarith
  have hζ : TauCeti.IsSmoothForm 𝓘₇ 1 (S.toForm η) := S.c1X η
  obtain ⟨hμfin, hμle⟩ := hμ i S v
  set μ : TauCeti.RoughForm 𝓘₇ (D i).M ℝ 4 := muGen (D i).φ (S.toVF v) (S.toFn v) with hμdef
  set NX := (H.G.atlas i).weightedNorm 1 δ 0 (S.toForm η) with hNX
  have hNXe : NX = ENNReal.ofReal ‖η‖ := by
    rw [S.normX η, ENNReal.ofReal_toReal (S.finX η)]
  set Nμ := (H.G.atlas i).weightedNorm 0 δ 1 μ with hNμ
  have key : ∀ x, ScaleAtlas.weight (D i) δ 1 x *
      holderENormOn 0 α (ball (0 : E7) H.G.c₀)
        ((H.G.atlas i).scaledReading (k := 1) (fun y => ddP (atPoint (k := 3) (D i).φ y)
          (atPoint (k := 3) (S.toForm η) y) (atPoint (k := 4) μ y)) x) ≤
        ENNReal.ofReal K * ENNReal.ofReal (2 * W * r) * Nμ := by
    intro x
    have hρ := (D i).ρ_pos x
    have hw : 0 < (D i).w δ x := Real.rpow_pos_of_pos (div_pos hρ hLb) _
    have hwW : (D i).w δ x ≤ W := hd_w_le (D i) H.hδ0.le x
    have hadm := scaledReading_phi_admissible (D i) (H.G.atlas i) x
    set e : E7 → Alt 3 := (H.G.atlas i).scaledReading (S.toForm η) x with he
    set m : E7 → Alt 4 := (H.G.atlas i).scaledReading μ x with hm
    have hc1 : ContDiffOn ℝ 1 e (ball 0 H.G.c₀) :=
      ((H.G.atlas i).contDiff_scaledReading (S.toForm η) hζ x).contDiffOn
    have hw0 : ScaleAtlas.weight (D i) δ 0 x = ENNReal.ofReal ((D i).w δ x)⁻¹ := by
      unfold ScaleAtlas.weight
      rw [Real.rpow_zero, mul_one]
    have hw1 : ScaleAtlas.weight (D i) δ 1 x =
        ENNReal.ofReal ((D i).w δ x)⁻¹ * ENNReal.ofReal ((D i).ρ x) := by
      unfold ScaleAtlas.weight
      rw [Real.rpow_one, ENNReal.ofReal_mul (inv_nonneg.2 hw.le)]
    -- H1(e) ≤ w ‖η‖
    have hH1 : holderENormOn 1 α (ball (0 : E7) H.G.c₀) e ≤ ENNReal.ofReal ((D i).w δ x * ‖η‖) := by
      have h1 : ScaleAtlas.weight (D i) δ 0 x * holderENormOn 1 α (ball (0 : E7) H.G.c₀) e ≤ NX := by
        rw [hNX, ScaleAtlas.weightedNorm_eq]
        exact le_iSup (fun x => ScaleAtlas.weight (D i) δ 0 x *
          holderENormOn 1 α (ball (0 : E7) H.G.c₀) ((H.G.atlas i).scaledReading (S.toForm η) x)) x
      rw [hw0, hNXe] at h1
      have h2 : ENNReal.ofReal ((D i).w δ x) * (ENNReal.ofReal ((D i).w δ x)⁻¹ *
          holderENormOn 1 α (ball (0 : E7) H.G.c₀) e) = holderENormOn 1 α (ball (0 : E7) H.G.c₀) e := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hw.le, mul_inv_cancel₀ hw.ne', ENNReal.ofReal_one, one_mul]
      calc _ = ENNReal.ofReal ((D i).w δ x) * (ENNReal.ofReal ((D i).w δ x)⁻¹ *
          holderENormOn 1 α (ball (0 : E7) H.G.c₀) e) := h2.symm
        _ ≤ ENNReal.ofReal ((D i).w δ x) * ENNReal.ofReal ‖η‖ := by gcongr
        _ = _ := (ENNReal.ofReal_mul hw.le).symm
    have hH0 : holderENormOn 0 α (ball (0 : E7) H.G.c₀) e ≤ ENNReal.ofReal (2 * W * r) := by
      have h := gh_h0_le_h1 (c := (0 : E7)) (r := H.G.c₀) H.hα1.le H.G.c₀_lt_one.le
        (hc1.differentiableOn (by simp))
      refine h.trans ?_
      calc 2 * holderENormOn 1 α (ball (0 : E7) H.G.c₀) e ≤ 2 * ENNReal.ofReal ((D i).w δ x * ‖η‖) := by gcongr
        _ = ENNReal.ofReal (2 * ((D i).w δ x * ‖η‖)) := by
            rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]; simp
        _ ≤ ENNReal.ofReal (2 * W * r) := by
            apply ENNReal.ofReal_le_ofReal
            calc 2 * ((D i).w δ x * ‖η‖) ≤ 2 * (W * r) := by gcongr
              _ = _ := by ring
    have hH0r : holderENormOn 0 α (ball (0 : E7) H.G.c₀) e ≤ ENNReal.ofReal r₂ :=
      hH0.trans (ENNReal.ofReal_le_ofReal h2Wr)
    obtain ⟨hpos, hEb⟩ := hKe ((H.G.atlas i).scaledReading (D i).φ x) e m hadm hH0r
    have hcong : holderENormOn 0 α (ball (0 : E7) H.G.c₀)
        ((H.G.atlas i).scaledReading (k := 1) (fun y => ddP (atPoint (k := 3) (D i).φ y)
          (atPoint (k := 3) (S.toForm η) y) (atPoint (k := 4) μ y)) x) =
        holderENormOn 0 α (ball (0 : E7) H.G.c₀) (fun p => ddP ((H.G.atlas i).scaledReading (D i).φ x p) (e p) (m p)) :=
      gh_h0_congr α _ (fun p hp => hd_dd_reading (D i) (H.G.atlas i) (S.toForm η) μ x p hp (hpos p hp))
    rw [hcong, hw1]
    have hwm : ENNReal.ofReal ((D i).w δ x)⁻¹ * ENNReal.ofReal ((D i).ρ x) *
        holderENormOn 0 α (ball (0 : E7) H.G.c₀) m ≤ Nμ := by
      rw [hNμ, ScaleAtlas.weightedNorm_eq]
      have := le_iSup (fun x => ScaleAtlas.weight (D i) δ 1 x *
        holderENormOn 0 α (ball (0 : E7) H.G.c₀) ((H.G.atlas i).scaledReading μ x)) x
      rwa [hw1] at this
    calc ENNReal.ofReal ((D i).w δ x)⁻¹ * ENNReal.ofReal ((D i).ρ x) *
          holderENormOn 0 α (ball (0 : E7) H.G.c₀) (fun p => ddP ((H.G.atlas i).scaledReading (D i).φ x p) (e p) (m p))
        ≤ ENNReal.ofReal ((D i).w δ x)⁻¹ * ENNReal.ofReal ((D i).ρ x) *
          (ENNReal.ofReal K * holderENormOn 0 α (ball (0 : E7) H.G.c₀) e *
            holderENormOn 0 α (ball (0 : E7) H.G.c₀) m) := mul_le_mul' le_rfl hEb
      _ = ENNReal.ofReal K * holderENormOn 0 α (ball (0 : E7) H.G.c₀) e *
          (ENNReal.ofReal ((D i).w δ x)⁻¹ * ENNReal.ofReal ((D i).ρ x) *
            holderENormOn 0 α (ball (0 : E7) H.G.c₀) m) := by ring
      _ ≤ ENNReal.ofReal K * ENNReal.ofReal (2 * W * r) * Nμ := by gcongr
  have hbound : (H.G.atlas i).weightedNorm 0 δ 1 (fun y => ddP (atPoint (k := 3) (D i).φ y)
      (atPoint (k := 3) (S.toForm η) y) (atPoint (k := 4) μ y)) ≤
      ENNReal.ofReal K * ENNReal.ofReal (2 * W * r) * Nμ := by
    exact (le_of_eq (ScaleAtlas.weightedNorm_eq (H.G.atlas i) 0 δ 1 _)).trans (iSup_le key)
  have hne : ENNReal.ofReal K * ENNReal.ofReal (2 * W * r) * Nμ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hμfin
  have h := ENNReal.toReal_mono hne hbound
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hK0,
    ENNReal.toReal_ofReal (by positivity)] at h
  refine h.trans ?_
  have hN : Nμ.toReal ≤ Cμ * ‖v‖ := hμle
  calc K * (2 * W * r) * Nμ.toReal ≤ K * (2 * W * r) * (Cμ * ‖v‖) := by gcongr
    _ = 2 * K * Cμ * W * r * ‖v‖ := by ring

end Existence
end EinsteinSmallDiameter
