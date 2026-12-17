import EinsteinSmallDiameter.Existence.BlowupCoreSteps
import EinsteinSmallDiameter.Existence.BlowupReadingsAuxC3

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set

namespace EinsteinSmallDiameter
namespace Existence
open Models Construction
local notation "𝓘₇" => 𝓘(ℝ, E7)
variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

theorem bcsa_wProj_norm_le (p : E7) : ‖wProj p‖ ≤ ‖p‖ := by
  have h1 := EuclideanSpace.norm_eq (wProj p : EuclideanSpace ℝ (Fin 4))
  have h2 := EuclideanSpace.norm_eq (p : EuclideanSpace ℝ (Fin 7))
  refine h1.trans_le (le_of_le_of_eq ?_ h2.symm)
  apply Real.sqrt_le_sqrt
  have : ∀ j : Fin 4, ‖(wProj p).ofLp j‖ ^ 2 =
      ‖p.ofLp (![0, 4, 5, 6] j)‖ ^ 2 := by
    intro j; congr 2
  simp only [this]
  have hinj : Function.Injective (![0, 4, 5, 6] : Fin 4 → Fin 7) := by decide
  rw [← Finset.sum_image (f := fun k : Fin 7 => ‖p.ofLp k‖ ^ 2)
    (g := (![0, 4, 5, 6] : Fin 4 → Fin 7)) (fun a _ b _ h => hinj h)]
  exact Finset.sum_le_univ_sum_of_nonneg (fun k => by positivity)

/-- Local `C^{1,α}` data of the core readings. -/
theorem bcsa_core_local (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : CoreSeq H i x) (η : ∀ n, TauCeti.RoughForm 𝓘₇ (D (i n)).M ℝ 3)
    (hη1 : ∀ n, TauCeti.IsSmoothForm 𝓘₇ 1 (η n))
    (hηb : ∀ n, (H.G.atlas (i n)).weightedNorm 1 δ 0 (η n) ≤ 1) (T B : ℝ)
    (hB : ∀ y : H.Yc.ah.Y, H.Yc.ah.r y ≤ T → ∀ w ∈ ball (0 : E4) (1 / 4),
      H.Yc.ah.r (H.models.chartY y w) ≤ B) :
    ∃ ρ'' X : ℝ, 0 < ρ'' ∧ ρ'' ≤ 1 ∧ 0 ≤ X ∧ ∀ᶠ n in atTop,
      ∀ t₀ : EuclideanSpace ℝ (Fin 3), ‖t₀‖ ≤ T → ∀ y : H.Yc.ah.Y, H.Yc.ah.r y ≤ T →
        ∀ p ∈ ball (0 : E7) (1 / 4),
        BrcData α (brcRead (D (i n)) δ (x n) 3
          (fun q => S.Ψ n (t₀ + tProj q) (H.models.chartY y (wProj q))) (η n)) (ball p ρ'') X := by
  classical
  have hα1 : α ≤ 1 := H.hα1.le
  obtain ⟨K, hK0, hKs⟩ := brcSpec_exists 3 hα1
  have ht := S.ht
  set r : ℝ := S.t with hr
  have hrpos : 0 < r := ht.1
  set ρ'' : ℝ := min (H.models.r₂ r) 1 with hρ''
  have hρ''pos : 0 < ρ'' := lt_min (H.models.r₂_pos r hrpos) one_pos
  have hρ''le : ρ'' ≤ 1 := min_le_right _ _
  set CT : ℝ := max (H.models.CA r) 0 with hCT
  have hCT0 : 0 ≤ CT := le_max_right _ _
  set Bm : ℝ := max B 1 with hBm
  set X : ℝ := ((r / 2) ^ δ * (Bm + 2) ^ 3) * (K * (1 + CT) ^ (3 + 2)) with hX
  have hXnn : 0 ≤ X := by
    have : 0 ≤ (r / 2) ^ δ := Real.rpow_nonneg (by positivity) _
    have : 0 ≤ Bm + 2 := by linarith [le_max_right B 1]
    positivity
  refine ⟨ρ'', X, hρ''pos, hρ''le, hXnn, ?_⟩
  have hR := H.models.hR.comp hi
  have hε := (H.models.hε.comp hi).eventually (gt_mem_nhds (half_pos hrpos))
  filter_upwards [hR.eventually_ge_atTop T, hε] with n hRn hen
  intro t₀ ht₀ y hy p hp
  simp only [Function.comp] at hen hRn
  have hT0 : 0 ≤ T := (norm_nonneg _).trans ht₀
  obtain ⟨-, -, h3⟩ := S.charts n
  obtain ⟨-, -, h3'⟩ := h3 t₀ (ht₀.trans hRn) y (hy.trans hRn)
  have hp2 : p ∈ ball (0 : E7) (1 / 2) := ball_subset_ball (by norm_num) hp
  have hb := h3' p hp2
  have hw : wProj p ∈ ball (0 : E4) (1 / 4) := by
    rw [mem_ball_zero_iff] at hp ⊢
    exact (bcsa_wProj_norm_le p).trans_lt hp
  have hrB := hB y hy _ hw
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
  have e2 : t ^ 3 ≤ (Bm + 2) ^ 3 := pow_le_pow_left₀ (hpos.le.trans hlow) hup 3
  have e3 : 0 ≤ K * (1 + CT) ^ (3 + 2) := by positivity
  have e4 : 0 ≤ t ^ δ := Real.rpow_nonneg (hpos.le.trans hlow) _
  have e5 : 0 ≤ (r / 2) ^ δ := Real.rpow_nonneg hpos.le _
  have e6 : 0 ≤ t ^ 3 := pow_nonneg (hpos.le.trans hlow) 3
  calc t ^ δ * t ^ 3 * (K * (1 + CT) ^ (3 + 2)) ≤ ((r / 2) ^ δ * (Bm + 2) ^ 3) *
        (K * (1 + CT) ^ (3 + 2)) := by gcongr
    _ = X := rfl


/-- **Boundedness of the core readings** (hypothesis `hB`, the (A2) clause that the core charts
`chartY y` do not move `y` far: `∀ T, ∃ B, r y ≤ T → ‖w‖ < 1/4 → r (chartY y w) ≤ B`). -/
theorem core_readings_bounded' (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : CoreSeq H i x) (F : ContraForms H i x) (T : ℝ)
    (hB : ∃ B : ℝ, ∀ y : H.Yc.ah.Y, H.Yc.ah.r y ≤ T → ∀ w ∈ ball (0 : E4) (1 / 4),
      H.Yc.ah.r (H.models.chartY y w) ≤ B) :
    ∃ C : ℝ≥0, ∀ᶠ n in atTop, ∀ t₀ : EuclideanSpace ℝ (Fin 3), ‖t₀‖ ≤ T →
      ∀ y : H.Yc.ah.Y, H.Yc.ah.r y ≤ T →
        (∀ p ∈ ball (0 : E7) (1 / 4),
          ‖rescRead (D (i n)) δ (x n) (fun q => S.Ψ n (t₀ + tProj q) (H.models.chartY y (wProj q)))
            (F.η n) p‖ ≤ C ∧
          ‖fderiv ℝ (rescRead (D (i n)) δ (x n)
            (fun q => S.Ψ n (t₀ + tProj q) (H.models.chartY y (wProj q))) (F.η n)) p‖ ≤ C) ∧
        HolderOnWith C α (fderiv ℝ (rescRead (D (i n)) δ (x n)
          (fun q => S.Ψ n (t₀ + tProj q) (H.models.chartY y (wProj q))) (F.η n))) (ball 0 (1 / 4)) := by
  obtain ⟨B, hB⟩ := hB
  obtain ⟨ρ'', X, hρ, -, hX, hev⟩ := bcsa_core_local H hi S F.η F.smooth F.bound T B hB
  refine ⟨(X + 2 * X * ρ'' ^ (-(α : ℝ))).toNNReal, ?_⟩
  filter_upwards [hev] with n hn t₀ ht₀ y hy
  exact brcData_patch hρ hX (fun q hq => hn t₀ ht₀ y hy q hq)

end Existence
end EinsteinSmallDiameter
