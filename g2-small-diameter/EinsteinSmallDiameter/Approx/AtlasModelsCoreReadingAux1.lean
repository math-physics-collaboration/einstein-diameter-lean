import EinsteinSmallDiameter.Existence.HolderBall
import EinsteinSmallDiameter.Existence.Pointwise
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# AtlasModelsCoreReadingAux1: generic transfer of jets and `C^{1,α}` from `C²`

Generic analysis used by `coH_reading` (and `coH_reading_c3`):
* `coRA_pull_norm` — `‖pullAlt B ω‖ ≤ ‖B‖ᵏ ‖ω‖`;
* `coRA_iter_transfer` — jets of `p ↦ pullAlt B (G (L p + c))` (`L` linear): `‖D^j‖ ≤ ‖B‖ᵏ ‖L‖ʲ ‖D^j G‖`;
* `coRA_holder_of_C2` — on the ball `B(0, 1/2)`: `‖g‖_{C^{1,α}} ≤ b₀ + b₁ + 2 b₂` from pointwise bounds of `D⁰, D¹, D²`
  (mean value inequality on the convex ball: no covering of the ball by small charts and no recombination of Hölder
  seminorms is needed, because the jets are bounded at EVERY point of the ball, each through its own re-centred chart);
* `coRA_transfer_holder` — the two combined: if around every point `p` of `B(0,1/2)` the function `F` is
  `pullAlt B (G (L · + c))` with `G` `C²`-bounded by `E` at `L p + c`, then `‖F‖_{C^{1,α}(B(0,1/2))} ≤ b^k (1 + Λ + 2Λ²) E`.
-/

open scoped ContDiff NNReal ENNReal
open Metric Set

namespace EinsteinSmallDiameter
namespace Approx
namespace CoreReadingA1

open Existence

/-- `pullAlt B` as a continuous linear map of `Alt k`. -/
noncomputable def pullCLM {k : ℕ} (B : E7 →L[ℝ] E7) : Alt k →L[ℝ] Alt k :=
  ContinuousAlternatingMap.compContinuousLinearMapCLM B

theorem pullCLM_apply {k : ℕ} (B : E7 →L[ℝ] E7) (w : Alt k) : pullCLM B w = pullAlt B w := rfl

theorem coRA_pull_norm {k : ℕ} (B : E7 →L[ℝ] E7) (w : Alt k) : ‖pullAlt B w‖ ≤ ‖B‖ ^ k * ‖w‖ := by
  have := ContinuousAlternatingMap.norm_compContinuousLinearMap_le w B
  simp only [Fintype.card_fin] at this
  unfold pullAlt
  linarith [mul_comm ‖w‖ (‖B‖ ^ k)]

theorem pullCLM_norm {k : ℕ} (B : E7 →L[ℝ] E7) : ‖(pullCLM B : Alt k →L[ℝ] Alt k)‖ ≤ ‖B‖ ^ k :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => coRA_pull_norm B w

/-- **Jets of a transferred reading.** `‖D^j (pullAlt B ∘ G ∘ (L · + c)) p‖ ≤ ‖B‖ᵏ ‖L‖ʲ ‖D^j G (L p + c)‖`. -/
theorem coRA_iter_transfer {k : ℕ} {G : E7 → Alt k} {n : ℕ} (hG : ContDiff ℝ n G) (B L : E7 →L[ℝ] E7) (c p : E7)
    {j : ℕ} (hj : j ≤ n) :
    ‖iteratedFDeriv ℝ j (fun p' => pullAlt B (G (L p' + c))) p‖ ≤
      ‖B‖ ^ k * (‖L‖ ^ j * ‖iteratedFDeriv ℝ j G (L p + c)‖) := by
  set G' : E7 → Alt k := fun q => G (q + c) with hG'
  have hG'c : ContDiff ℝ n G' := hG.comp (contDiff_id.add contDiff_const)
  have hGL : ContDiff ℝ n (G' ∘ L) := hG'c.comp L.contDiff
  have e : (fun p' => pullAlt B (G (L p' + c))) = (pullCLM B : Alt k →L[ℝ] Alt k) ∘ (G' ∘ L) := by
    funext p'; rfl
  rw [e]
  have h1 := (pullCLM B : Alt k →L[ℝ] Alt k).norm_iteratedFDeriv_comp_left (x := p) hGL.contDiffAt
    (n := j) (by exact_mod_cast hj)
  have h2 : iteratedFDeriv ℝ j (G' ∘ L) p = (iteratedFDeriv ℝ j G' (L p)).compContinuousLinearMap fun _ => L :=
    L.iteratedFDeriv_comp_right hG'c p (by exact_mod_cast hj)
  have h3 : ‖iteratedFDeriv ℝ j (G' ∘ L) p‖ ≤ ‖iteratedFDeriv ℝ j G' (L p)‖ * ‖L‖ ^ j := by
    rw [h2]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp
  have h4 : iteratedFDeriv ℝ j G' (L p) = iteratedFDeriv ℝ j G (L p + c) :=
    iteratedFDeriv_comp_add_right j c (L p)
  rw [h4] at h3
  calc _ ≤ ‖(pullCLM B : Alt k →L[ℝ] Alt k)‖ * ‖iteratedFDeriv ℝ j (G' ∘ L) p‖ := h1
    _ ≤ ‖B‖ ^ k * (‖iteratedFDeriv ℝ j G (L p + c)‖ * ‖L‖ ^ j) := by
        gcongr
        exact pullCLM_norm B
    _ = _ := by ring

/-- **`C^{1,α}` on `B(0, 1/2)` from pointwise bounds of the jets of order `≤ 2`** (`α ≤ 1`). -/
theorem coRA_holder_of_C2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} (hα : α ≤ 1)
    {g : E7 → F} (hg : ContDiff ℝ 2 g) {b₀ b₁ b₂ : ℝ}
    (h0 : ∀ p ∈ ball (0 : E7) (1 / 2), ‖g p‖ ≤ b₀)
    (h1 : ∀ p ∈ ball (0 : E7) (1 / 2), ‖iteratedFDeriv ℝ 1 g p‖ ≤ b₁)
    (h2 : ∀ p ∈ ball (0 : E7) (1 / 2), ‖iteratedFDeriv ℝ 2 g p‖ ≤ b₂) :
    holderENormOn 1 α (ball 0 (1 / 2)) g ≤ ENNReal.ofReal (b₀ + b₁ + 2 * b₂) := by
  have hb0 : 0 ≤ b₀ := (norm_nonneg _).trans (h0 0 (by simp))
  have hb1 : 0 ≤ b₁ := (norm_nonneg _).trans (h1 0 (by simp))
  have hb2 : 0 ≤ b₂ := (norm_nonneg _).trans (h2 0 (by simp))
  unfold holderENormOn
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hS0 : (⨆ x ∈ ball (0 : E7) (1 / 2), ‖iteratedFDeriv ℝ 0 g x‖ₑ) ≤ ENNReal.ofReal b₀ := by
    refine iSup₂_le fun p hp => ?_
    rw [← ofReal_norm, norm_iteratedFDeriv_zero]
    exact ENNReal.ofReal_le_ofReal (h0 p hp)
  have hS1 : (⨆ x ∈ ball (0 : E7) (1 / 2), ‖iteratedFDeriv ℝ 1 g x‖ₑ) ≤ ENNReal.ofReal b₁ := by
    refine iSup₂_le fun p hp => ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (h1 p hp)
  have hdiff : DifferentiableOn ℝ (iteratedFDeriv ℝ 1 g) (ball 0 (1 / 2)) := by
    have : ContDiff ℝ 1 (iteratedFDeriv ℝ 1 g) := hg.iteratedFDeriv_right (by norm_num)
    exact (this.differentiable (by norm_num)).differentiableOn
  have hH := eHolderNorm_le_two_mul_sup_fderiv hα (c := (0 : E7)) (r := 1 / 2) (by norm_num) hdiff
  have hS2 : (⨆ x ∈ ball (0 : E7) (1 / 2), ‖fderiv ℝ (iteratedFDeriv ℝ 1 g) x‖ₑ) ≤ ENNReal.ofReal b₂ := by
    refine iSup₂_le fun p hp => ?_
    rw [← ofReal_norm, norm_fderiv_iteratedFDeriv]
    exact ENNReal.ofReal_le_ofReal (h2 p hp)
  calc _ ≤ ENNReal.ofReal b₀ + ENNReal.ofReal b₁ + 2 * ENNReal.ofReal b₂ := by
        gcongr
        exact hH.trans (by gcongr)
    _ = ENNReal.ofReal (b₀ + b₁ + 2 * b₂) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add hb0 hb1,
          ENNReal.ofReal_mul (by norm_num)]
        simp

/-- **Transfer of `C²` bounds through re-centred linear charts, and `C^{1,α}` on `B(0, 1/2)`.** If `F` is `C²` and, for every
`p` of the ball, there are `B, L, c, G` with `F = pullAlt B ∘ G ∘ (L · + c)` (everywhere), `G` `C²` with jets `≤ E` at `L p + c`,
`‖B‖ ≤ b`, `‖L‖ ≤ Λ`, then `‖F‖_{C^{1,α}(B(0,1/2))} ≤ bᵏ (1 + Λ + 2Λ²) E`. -/
theorem coRA_transfer_holder {k : ℕ} {α : ℝ≥0} (hα : α ≤ 1) {F : E7 → Alt k} (hF : ContDiff ℝ 2 F)
    {b Λ E : ℝ} (hb : 0 ≤ b) (hΛ : 0 ≤ Λ)
    (hrep : ∀ p ∈ ball (0 : E7) (1 / 2), ∃ (B L : E7 →L[ℝ] E7) (c : E7) (G : E7 → Alt k),
      ContDiff ℝ 2 G ∧ ‖B‖ ≤ b ∧ ‖L‖ ≤ Λ ∧ F = (fun p' => pullAlt B (G (L p' + c))) ∧
      ∀ j ≤ 2, ‖iteratedFDeriv ℝ j G (L p + c)‖ ≤ E) :
    holderENormOn 1 α (ball 0 (1 / 2)) F ≤ ENNReal.ofReal (b ^ k * (1 + Λ + 2 * Λ ^ 2) * E) := by
  have key : ∀ p ∈ ball (0 : E7) (1 / 2), ∀ j ≤ 2, ‖iteratedFDeriv ℝ j F p‖ ≤ b ^ k * (Λ ^ j * E) := by
    intro p hp j hj
    obtain ⟨B, L, c, G, hG, hB, hL, hFe, hjet⟩ := hrep p hp
    have h := coRA_iter_transfer (n := 2) hG B L c p hj
    rw [← hFe] at h
    refine h.trans ?_
    gcongr
    exact hjet j hj
  have h0 : ∀ p ∈ ball (0 : E7) (1 / 2), ‖F p‖ ≤ b ^ k * (Λ ^ 0 * E) := by
    intro p hp
    have := key p hp 0 (by norm_num)
    rwa [norm_iteratedFDeriv_zero] at this
  refine (coRA_holder_of_C2 hα hF h0 (fun p hp => key p hp 1 (by norm_num))
    (fun p hp => key p hp 2 (by norm_num))).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  ring

end CoreReadingA1
end Approx
end EinsteinSmallDiameter
