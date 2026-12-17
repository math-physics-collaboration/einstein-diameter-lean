import EinsteinSmallDiameter.Existence.PackageSplit1AuxN2
import EinsteinSmallDiameter.Existence.PackageSplit2AuxD5

/-!
# Helpers of `PackageSplit1.lean`: `‖τ₀⁻¹ B_φ(f)‖_{C^{0,α}_{δ;1}} ≤ C_B ‖f‖_Y`

Chartwise (`hd_noether_reading`, `hd_chartNoether`); the torsion enters through `H.torsion` (`‖T̃₁‖_{C^{1,α}} ≤ ε₂|τ₀|`,
no weights), the scalings `ρ⁻⁴Φ^*f`, `ρ⁻⁵Φ^*df` are those of `scaledReading` (verified: no `ρ` factors remain).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory Metric Set

namespace EinsteinSmallDiameter
namespace Existence
open G2

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

set_option maxRecDepth 200000 in
theorem hd_noether_wnorm (H : L2Hyps D α δ) : ∃ CB : ℝ, 0 ≤ CB ∧ ∀ᶠ i in atTop,
    ∀ (S : Spaces (D i) (H.G.atlas i) δ (H.κ i)) (f : S.Y),
      (H.G.atlas i).weightedNorm 0 δ 1 (noetherForm (D i).φ (D i).τ₀ (S.toForm4 f) (S.dY f)) ≠ ⊤ ∧
      ((H.G.atlas i).weightedNorm 0 δ 1
        (noetherForm (D i).φ (D i).τ₀ (S.toForm4 f) (S.dY f))).toReal ≤ CB * ‖f‖ := by
  obtain ⟨Kn, hKn0, hKn⟩ := hd_chartNoether (c₀ := H.G.c₀) (C₀ := H.G.C₀) (α := α)
    H.G.c₀_lt_one.le H.hα1.le
  obtain ⟨e, he, -, hT⟩ := H.torsion.ε₂
  have hev : ∀ᶠ i in atTop, e i ≤ 1 := he.eventually (ge_mem_nhds one_pos)
  refine ⟨3 * Kn, by positivity, ?_⟩
  filter_upwards [hev] with i hei S f
  have hρ0 : ∀ x, 0 < (D i).ρ x := (D i).ρ_pos
  have hτ := (D i).τ₀_ne
  have hτa : 0 < |(D i).τ₀| := abs_pos.2 hτ
  obtain ⟨hfin1, hfin2⟩ := S.finY f
  set Nf := (H.G.atlas i).weightedNorm 0 δ 1 (S.toForm4 f) with hNf
  set Nd := (H.G.atlas i).weightedNorm 0 δ 1 (S.dY f) with hNd
  have key : ∀ x, ScaleAtlas.weight (D i) δ 1 x *
      holderENormOn 0 α (ball (0 : E7) H.G.c₀)
        ((H.G.atlas i).scaledReading (k := 1)
          (noetherForm (D i).φ (D i).τ₀ (S.toForm4 f) (S.dY f)) x) ≤
        ENNReal.ofReal (3 * Kn) * (Nf + ENNReal.ofReal |(D i).τ₀|⁻¹ * Nd) := by
    intro x
    have hρ := hρ0 x
    have hadm := scaledReading_phi_admissible (D i) (H.G.atlas i) x
    set T : E7 → Alt 4 := (H.G.atlas i).scaledReading (k := 4) (D i).T₁ x with hTdef
    set F : E7 → Alt 4 := (H.G.atlas i).scaledReading (S.toForm4 f) x with hF
    set dF : E7 → Alt 5 := (H.G.atlas i).scaledReading (S.dY f) x with hdF
    have hcong : holderENormOn 0 α (ball (0 : E7) H.G.c₀)
        ((H.G.atlas i).scaledReading (k := 1)
          (noetherForm (D i).φ (D i).τ₀ (S.toForm4 f) (S.dY f)) x) =
        holderENormOn 0 α (ball (0 : E7) H.G.c₀) (fun p => ((D i).τ₀)⁻¹ • sdoRatB44
          ((H.G.atlas i).scaledReading (D i).φ x p)
          (T p + (D i).τ₀ • Theta ((H.G.atlas i).scaledReading (D i).φ x p)) (F p) +
          (-((D i).τ₀)⁻¹) • sdoRatB35 ((H.G.atlas i).scaledReading (D i).φ x p)
            ((H.G.atlas i).scaledReading (D i).φ x p) (dF p)) :=
      gh_h0_congr α _ (fun p hp => hd_noether_reading (D i) (H.G.atlas i) (S.toForm4 f) (S.dY f) x p hp)
    have hEb := hKn (D i).τ₀ hτ ((H.G.atlas i).scaledReading (D i).φ x) T F dF hadm
    -- T̃ is small
    have hT1 : (H.G.atlas i).weightedNorm 1 0 0 (D i).T₁ ≤ ENNReal.ofReal (e i * |(D i).τ₀|) := hT i
    have hTsm : holderENormOn 1 α (ball (0 : E7) H.G.c₀) T ≤ ENNReal.ofReal (e i * |(D i).τ₀|) := by
      have h1 : ScaleAtlas.weight (D i) 0 0 x * holderENormOn 1 α (ball (0 : E7) H.G.c₀) T ≤
          (H.G.atlas i).weightedNorm 1 0 0 (D i).T₁ := by
        rw [ScaleAtlas.weightedNorm_eq]
        exact le_iSup (fun x => ScaleAtlas.weight (D i) 0 0 x *
          holderENormOn 1 α (ball (0 : E7) H.G.c₀) ((H.G.atlas i).scaledReading (D i).T₁ x)) x
      have hw00 : ScaleAtlas.weight (D i) 0 0 x = 1 := by
        unfold ScaleAtlas.weight G2Datum.w
        simp
      rw [hw00, one_mul] at h1
      exact h1.trans hT1
    have hTd : DifferentiableOn ℝ T (ball (0 : E7) H.G.c₀) := by
      have hT1s : TauCeti.IsSmoothForm 𝓘₇ 1 (D i).T₁ :=
        (SolvOpsAux.sdo_T₁_smooth (D i)).of_le (by simp)
      exact (((H.G.atlas i).contDiff_scaledReading (D i).T₁ hT1s x).differentiable (by simp)).differentiableOn
    have hT0 : holderENormOn 0 α (ball (0 : E7) H.G.c₀) T ≤ 2 * ENNReal.ofReal |(D i).τ₀| := by
      have h := gh_h0_le_h1 (c := (0 : E7)) (r := H.G.c₀) H.hα1.le H.G.c₀_lt_one.le hTd
      refine h.trans ?_
      calc 2 * holderENormOn 1 α (ball (0 : E7) H.G.c₀) T ≤ 2 * ENNReal.ofReal (e i * |(D i).τ₀|) := by gcongr
        _ ≤ 2 * ENNReal.ofReal |(D i).τ₀| := by
            gcongr
            calc e i * |(D i).τ₀| ≤ 1 * |(D i).τ₀| := by gcongr
              _ = _ := one_mul _
    set a : ℝ≥0∞ := ENNReal.ofReal |(D i).τ₀|⁻¹ with ha
    have hττ : a * ENNReal.ofReal |(D i).τ₀| = 1 := by
      rw [ha, ← ENNReal.ofReal_mul (inv_nonneg.2 hτa.le), inv_mul_cancel₀ hτa.ne', ENNReal.ofReal_one]
    have haT : a * holderENormOn 0 α (ball (0 : E7) H.G.c₀) T ≤ 2 := by
      calc a * holderENormOn 0 α (ball (0 : E7) H.G.c₀) T ≤ a * (2 * ENNReal.ofReal |(D i).τ₀|) := by gcongr
        _ = 2 * (a * ENNReal.ofReal |(D i).τ₀|) := by ring
        _ = 2 := by rw [hττ, mul_one]
    have hw1 : ∀ {k : ℕ} (u : TauCeti.RoughForm 𝓘₇ (D i).M ℝ k),
        ScaleAtlas.weight (D i) δ 1 x * holderENormOn 0 α (ball (0 : E7) H.G.c₀)
          ((H.G.atlas i).scaledReading u x) ≤ (H.G.atlas i).weightedNorm 0 δ 1 u := by
      intro k u
      rw [ScaleAtlas.weightedNorm_eq]
      exact le_iSup (fun x => ScaleAtlas.weight (D i) δ 1 x *
        holderENormOn 0 α (ball (0 : E7) H.G.c₀) ((H.G.atlas i).scaledReading u x)) x
    have hwF := hw1 (S.toForm4 f)
    have hwd := hw1 (S.dY f)
    set Hd := holderENormOn 0 α (ball (0 : E7) H.G.c₀) dF
    set Hf := holderENormOn 0 α (ball (0 : E7) H.G.c₀) F
    set HT := holderENormOn 0 α (ball (0 : E7) H.G.c₀) T
    set w1 := ScaleAtlas.weight (D i) δ 1 x
    have hbr : a * Hd + Hf + a * HT * Hf ≤ a * Hd + 3 * Hf := by
      calc a * Hd + Hf + a * HT * Hf ≤ a * Hd + Hf + 2 * Hf := by gcongr
        _ = a * Hd + 3 * Hf := by ring
    rw [hcong]
    calc w1 * holderENormOn 0 α (ball (0 : E7) H.G.c₀) (fun p => ((D i).τ₀)⁻¹ • sdoRatB44
          ((H.G.atlas i).scaledReading (D i).φ x p)
          (T p + (D i).τ₀ • Theta ((H.G.atlas i).scaledReading (D i).φ x p)) (F p) +
          (-((D i).τ₀)⁻¹) • sdoRatB35 ((H.G.atlas i).scaledReading (D i).φ x p)
            ((H.G.atlas i).scaledReading (D i).φ x p) (dF p))
        ≤ w1 * (ENNReal.ofReal Kn * (a * Hd + Hf + a * HT * Hf)) := mul_le_mul' le_rfl hEb
      _ ≤ w1 * (ENNReal.ofReal Kn * (a * Hd + 3 * Hf)) := by gcongr
      _ = ENNReal.ofReal Kn * (a * (w1 * Hd) + 3 * (w1 * Hf)) := by ring
      _ ≤ ENNReal.ofReal Kn * (a * Nd + 3 * Nf) := by gcongr
      _ ≤ ENNReal.ofReal Kn * (3 * (Nf + a * Nd)) := by
          gcongr
          have h3 : a * Nd ≤ 3 * (a * Nd) := by
            calc a * Nd = 1 * (a * Nd) := (one_mul _).symm
              _ ≤ 3 * (a * Nd) := mul_le_mul' (by norm_num) le_rfl
          calc a * Nd + 3 * Nf ≤ 3 * (a * Nd) + 3 * Nf := add_le_add h3 le_rfl
            _ = 3 * (Nf + a * Nd) := by ring
      _ = ENNReal.ofReal (3 * Kn) * (Nf + a * Nd) := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
          simp only [ENNReal.ofReal_ofNat]; ring
  have hbound : (H.G.atlas i).weightedNorm 0 δ 1 (noetherForm (D i).φ (D i).τ₀ (S.toForm4 f) (S.dY f)) ≤
      ENNReal.ofReal (3 * Kn) * (Nf + ENNReal.ofReal |(D i).τ₀|⁻¹ * Nd) := by
    exact (le_of_eq (ScaleAtlas.weightedNorm_eq (H.G.atlas i) 0 δ 1 _)).trans (iSup_le key)
  have hne : ENNReal.ofReal (3 * Kn) * (Nf + ENNReal.ofReal |(D i).τ₀|⁻¹ * Nd) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.2 ⟨hfin1, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin2⟩)
  refine ⟨ne_top_of_le_ne_top hne hbound, ?_⟩
  have h := ENNReal.toReal_mono hne hbound
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_add hfin1
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin2), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.2 hτa.le)] at h
  refine h.trans ?_
  have hY := S.normY f
  have hπ : 0 ≤ ‖S.πK f‖ := norm_nonneg _
  have : Nf.toReal + |(D i).τ₀|⁻¹ * Nd.toReal ≤ ‖f‖ := by rw [hY]; linarith
  exact mul_le_mul_of_nonneg_left this (by positivity)

end Existence
end EinsteinSmallDiameter
