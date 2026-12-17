import EinsteinSmallDiameter.Existence.BlowupCoreSplit1
import EinsteinSmallDiameter.Existence.BlowupCoreStepsAux1
import EinsteinSmallDiameter.Existence.BlowupReadingsAux
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Helpers for `BlowupCoreSplit2.lean`

`bcs2a_core_local`: local `C^{1,α}` data of the core readings in degree `k` for ONE chart
(copy of `bcsa_core_local`); `bcs2_model_inChartAt`: on the model space the coordinate expression of a
form is the form.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set

namespace EinsteinSmallDiameter
namespace Existence
open Models Construction
local notation "𝓘₇" => 𝓘(ℝ, E7)
variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

/-- Coordinate expression on the model space. -/
theorem bcs2_model_inChartAt (k : ℕ) (v : TauCeti.RoughForm 𝓘₇ E7 ℝ k) (x z : E7) :
    TauCeti.RoughForm.inChartAt v x z = v z := by
  ext w
  rw [TauCeti.RoughForm.inChartAt_apply]
  simp
  rfl

/-- Local `C^{1,α}` data of the core readings in degree `k`, for ONE chart `(t₀, y)`. -/
theorem bcs2a_core_local (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : CoreSeq H i x) {k : ℕ}
    (η : ∀ n, TauCeti.RoughForm 𝓘₇ (D (i n)).M ℝ k)
    (hη1 : ∀ n, TauCeti.IsSmoothForm 𝓘₇ 1 (η n))
    (hηb : ∀ n, (H.G.atlas (i n)).weightedNorm 1 δ 0 (η n) ≤ 1) (T B : ℝ)
    (t₀ : EuclideanSpace ℝ (Fin 3)) (ht₀ : ‖t₀‖ ≤ T) (y : H.Yc.ah.Y) (hy : H.Yc.ah.r y ≤ T)
    (hB : ∀ w ∈ ball (0 : E4) (1 / 4), H.Yc.ah.r (H.models.chartY y w) ≤ B) :
    ∃ ρ'' X : ℝ, 0 < ρ'' ∧ ρ'' ≤ 1 ∧ 0 ≤ X ∧ ∀ᶠ n in atTop,
        ∀ p ∈ ball (0 : E7) (1 / 4),
        BrcData α (brcRead (D (i n)) δ (x n) k
          (fun q => S.Ψ n (t₀ + tProj q) (H.models.chartY y (wProj q))) (η n)) (ball p ρ'') X := by
  classical
  have hα1 : α ≤ 1 := H.hα1.le
  obtain ⟨K, hK0, hKs⟩ := brcSpec_exists k hα1
  have ht := S.ht
  set r : ℝ := S.t with hr
  have hrpos : 0 < r := ht.1
  set ρ'' : ℝ := min (H.models.r₂ r) 1 with hρ''
  have hρ''pos : 0 < ρ'' := lt_min (H.models.r₂_pos r hrpos) one_pos
  have hρ''le : ρ'' ≤ 1 := min_le_right _ _
  set CT : ℝ := max (H.models.CA r) 0 with hCT
  have hCT0 : 0 ≤ CT := le_max_right _ _
  set Bm : ℝ := max B 1 with hBm
  set X : ℝ := ((r / 2) ^ δ * (Bm + 2) ^ k) * (K * (1 + CT) ^ (k + 2)) with hX
  have hXnn : 0 ≤ X := by
    have : 0 ≤ (r / 2) ^ δ := Real.rpow_nonneg (by positivity) _
    have : 0 ≤ Bm + 2 := by linarith [le_max_right B 1]
    positivity
  refine ⟨ρ'', X, hρ''pos, hρ''le, hXnn, ?_⟩
  have hR := H.models.hR.comp hi
  have hε := (H.models.hε.comp hi).eventually (gt_mem_nhds (half_pos hrpos))
  filter_upwards [hR.eventually_ge_atTop T, hε] with n hRn hen
  intro p hp
  simp only [Function.comp] at hen hRn
  obtain ⟨-, -, h3⟩ := S.charts n
  obtain ⟨-, -, h3'⟩ := h3 t₀ (ht₀.trans hRn) y (hy.trans hRn)
  have hp2 : p ∈ ball (0 : E7) (1 / 2) := ball_subset_ball (by norm_num) hp
  have hb := h3' p hp2
  have hw : wProj p ∈ ball (0 : E4) (1 / 4) := by
    rw [mem_ball_zero_iff] at hp ⊢
    exact (bcsa_wProj_norm_le p).trans_lt hp
  have hrB := hB _ hw
  rw [S.hY n] at hb
  set z := S.Ψ n (t₀ + tProj p) (H.models.chartY y (wProj p)) with hz
  set t := (D (i n)).ρ z / (D (i n)).ρ (x n) with ht'
  have hκ := S.hκ n
  have hκ1 := (S.m n).κ_le
  have hr1 : 1 ≤ max (H.Yc.ah.r (H.models.chartY y (wProj p))) 1 := le_max_right _ _
  have hr2 : max (H.Yc.ah.r (H.models.chartY y (wProj p))) 1 ≤ Bm := max_le_max hrB le_rfl
  rw [abs_le] at hb
  have hlow : r / 2 ≤ t := by
    have : r ≤ (S.m n).κ * max (H.Yc.ah.r (H.models.chartY y (wProj p))) 1 := by nlinarith
    linarith [hb.1]
  have hup : t ≤ Bm + 2 := by
    have : (S.m n).κ * max (H.Yc.ah.r (H.models.chartY y (wProj p))) 1 ≤ Bm := by
      calc _ ≤ 1 * max (H.Yc.ah.r (H.models.chartY y (wProj p))) 1 :=
            mul_le_mul_of_nonneg_right hκ1 (by linarith)
        _ ≤ Bm := by linarith
    have hεn : H.models.ε (i n) ≤ 1 := by
      have hrle : r ≤ 1 := ht.2
      linarith
    linarith [hb.2]
  obtain ⟨τ, -, hτ, hτN, hτ2⟩ := S.atlas n r hrpos hκ t₀ (ht₀.trans hRn) y (hy.trans hRn) p hp
  rw [S.hY n] at hτ
  have hsub : ball p ρ'' ⊆ ball p (H.models.r₂ r) := ball_subset_ball (min_le_left _ _)
  have key := brc_reading_local (H.G.atlas (i n)) hKs hK0 (x n) (hη1 n) (hηb n) hρ''le hCT0
    (hτ2.mono hsub)
    ((holderENormOn_mono 2 α hsub τ).trans
      (hτN.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))) (z := z)
    (fun q hq => hτ q (hsub hq))
  refine brcData_mono ?_ key
  rw [brc_w_ratio]
  have hpos : 0 < r / 2 := by positivity
  have e1 : t ^ δ ≤ (r / 2) ^ δ :=
    Real.rpow_le_rpow_of_nonpos hpos hlow H.hδ0.le
  have e2 : t ^ k ≤ (Bm + 2) ^ k := pow_le_pow_left₀ (hpos.le.trans hlow) hup k
  have e3 : 0 ≤ K * (1 + CT) ^ (k + 2) := by positivity
  have e4 : 0 ≤ t ^ δ := Real.rpow_nonneg (hpos.le.trans hlow) _
  have e5 : 0 ≤ (r / 2) ^ δ := Real.rpow_nonneg hpos.le _
  have e6 : 0 ≤ t ^ k := pow_nonneg (hpos.le.trans hlow) k
  calc t ^ δ * t ^ k * (K * (1 + CT) ^ (k + 2)) ≤ ((r / 2) ^ δ * (Bm + 2) ^ k) *
        (K * (1 + CT) ^ (k + 2)) := by gcongr
    _ = X := rfl

end Existence
end EinsteinSmallDiameter
