import EinsteinSmallDiameter.Approx.AtlasModelsArrCtx
import EinsteinSmallDiameter.Existence.LocalScaledAux

/-!
# Array readings, file 1: definitions and generic lemmas

* `arrErr3` — the error scale `hiErr + g_s Rm³/s` of the array reading (defined in `AtlasModelsArrCtx`;
  the scale `arrErr = hiErr + g_s Rm/s` is too small: the `C^{1,α}` norm of the reading near the planes is of order
  `g_s Rm^{2+α}/s`).
* `arrUp` — the bulk-cover lift of the array chart; `arrPsi_eq_up`: `Ψ_v = bulkMap ∘ arrUp v` for admissible `v`.
* `arrReadF` — the function `s⁻³Ψ_v^*φ_app − φ₀` whose `C^{1,α₀}` norm the reading lemma bounds.
* `arrR_holder_ball` — `C^{1,α₀}` norm on a ball of radius `≤ 1` from pointwise bounds of the jets of order `≤ 2`.
* `arrR_glue` — pointwise jet bounds on an open set from the two cases "far" (`c ≤ g` near the point) and "near"
  (`g < c` at the point), using only the continuity of the jets (the closure of the near set is handled by continuity, so
  no density statement about the level set `{g = c}` is needed).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

-- `arrErr3` (`hiErr + g_s Rm³/s`) is defined in
-- `AtlasModelsArrCtx.lean`, where the lemmas A2, A5, A6, A7 are stated with it.

/-- The bulk-cover lift of the array chart at `v`: `p ↦ bulkChartUp(c_v, s, afVec F (sqBall(13/10·rad v)(p − v)))`. -/
noncomputable def arrUp (I : ConstructionInput) (p₀ : BulkCover I.D) (fr : ArrFrame) (s : ℝ) (m : FlatModel)
    (v p : E7) : BulkCover I.D :=
  bulkChartUp I (arrCentre I p₀ fr s v) s (afVec fr.F (sqBall (13 / 10 * m.rad v) (p - v)))

/-- For admissible `v` the array chart is `bulkMap ∘ arrUp v` (by definition). -/
theorem arrPsi_eq_up (I : ConstructionInput) (p₀ : BulkCover I.D) (fr : ArrFrame) (s : ℝ) (m : FlatModel)
    (R : ℝ) {v : E7} (hv : v ∈ m.Adm R) (p : E7) :
    arrPsi I p₀ fr s m R v p = bulkMap I (arrUp I p₀ fr s m v p) := by
  unfold arrPsi arrUp
  rw [if_pos hv]

/-- The function bounded by the reading lemma: `p ↦ s⁻³ Ψ_v^*φ_app (p) − φ₀`. -/
noncomputable def arrReadF (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D)
    (fr : ArrFrame) (Rm : ℝ) (v : E7) : E7 → Alt 3 :=
  fun p ↦ ((Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀))⁻¹ ^ 3 •
    chartReading ((arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) v) (Sf.datum hI k).φ p - stdPhi

/-- **`C^{1,α₀}` on a ball of radius `≤ 1` from jets of order `≤ 2`** (mean value inequality; `α₀ = 1/2`, `|p − q| ≤ 2`). -/
theorem arrR_holder_ball {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E7 → F} {v : E7} {r : ℝ}
    (hr : r ≤ 1) (hf : ContDiffOn ℝ 2 f (ball v r)) {b : ℝ}
    (hb : ∀ x ∈ ball v r, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j f x‖ ≤ b) :
    holderENormOn 1 α₀ (ball v r) f ≤ ENNReal.ofReal (4 * b) := by
  have h0 : ∀ x ∈ ball v r, ‖f x‖ ≤ b := fun x hx => by
    have := hb x hx 0 (by norm_num)
    rwa [norm_iteratedFDeriv_zero] at this
  have h1 : ∀ x ∈ ball v r, ‖fderiv ℝ f x‖ ≤ b := fun x hx => by
    have := hb x hx 1 (by norm_num)
    rwa [norm_iteratedFDeriv_one] at this
  have h2 : ∀ x ∈ ball v r, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ b := fun x hx => by
    have := hb x hx 2 (by norm_num)
    rwa [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at this
  by_cases hne : (ball v r).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.1 hne]
    unfold holderENormOn
    simp
  obtain ⟨x₀, hx₀⟩ := hne
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (h0 x₀ hx₀)
  have hdiff1 : ∀ x ∈ ball v r, DifferentiableAt ℝ (fderiv ℝ f) x := fun x hx =>
    ((hf.contDiffAt (isOpen_ball.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hH : HolderOnWith (2 * b).toNNReal α₀ (fderiv ℝ f) (ball v r) := by
    refine holderOnWith_of_dist_le' fun p hp q hq => ?_
    rw [Real.coe_toNNReal _ (by positivity)]
    have hmv := (convex_ball v r).norm_image_sub_le_of_norm_fderiv_le hdiff1 h2 hq hp
    rw [dist_eq_norm, dist_eq_norm]
    have hpq : ‖p - q‖ ≤ 2 := by
      have h1' := mem_ball_iff_norm.1 hp
      have h2' := mem_ball_iff_norm.1 hq
      calc ‖p - q‖ = ‖(p - v) - (q - v)‖ := by congr 1; abel
        _ ≤ ‖p - v‖ + ‖q - v‖ := norm_sub_le _ _
        _ ≤ 2 := by linarith
    have hα : ‖p - q‖ ≤ 2 * ‖p - q‖ ^ ((α₀ : ℝ≥0) : ℝ) := by
      have hα0 : ((α₀ : ℝ≥0) : ℝ) = 1 / 2 := by
        unfold α₀; norm_num
      rw [hα0]
      have hn := norm_nonneg (p - q)
      have hsq : ‖p - q‖ ^ ((1 : ℝ) / 2) = Real.sqrt ‖p - q‖ := (Real.sqrt_eq_rpow _).symm
      rw [hsq]
      have hs := Real.sq_sqrt hn
      have hs0 := Real.sqrt_nonneg ‖p - q‖
      have hs2 : Real.sqrt ‖p - q‖ ≤ 2 := by
        nlinarith [Real.sqrt_nonneg ‖p - q‖]
      nlinarith
    calc ‖fderiv ℝ f p - fderiv ℝ f q‖ ≤ b * ‖p - q‖ := hmv
      _ ≤ b * (2 * ‖p - q‖ ^ ((α₀ : ℝ≥0) : ℝ)) := mul_le_mul_of_nonneg_left hα hb0
      _ = 2 * b * ‖p - q‖ ^ ((α₀ : ℝ≥0) : ℝ) := by ring
  refine (holderENormOn_one_le_of_bounds h0 h1 hH).trans ?_
  rw [← ENNReal.ofReal_add hb0 hb0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Gluing of pointwise jet bounds** (far/near alternative). On an open set `B` where `f` is `C²`: if the bound holds at
every point near which `c ≤ g` holds (far case) and at every point with `g < c` (near case), it holds on all of `B`: a point
of neither kind is a limit of near points, and the jets are continuous. -/
theorem arrR_glue {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E7 → F} {B : Set E7} (hB : IsOpen B)
    (hf : ContDiffOn ℝ 2 f B) {g : E7 → ℝ} {c b : ℝ}
    (hfar : ∀ x ∈ B, (∀ᶠ y in 𝓝 x, c ≤ g y) → ∀ j ≤ 2, ‖iteratedFDeriv ℝ j f x‖ ≤ b)
    (hnear : ∀ x ∈ B, g x < c → ∀ j ≤ 2, ‖iteratedFDeriv ℝ j f x‖ ≤ b) :
    ∀ x ∈ B, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j f x‖ ≤ b := by
  intro x hx j hj
  by_cases h : ∀ᶠ y in 𝓝 x, c ≤ g y
  · exact hfar x hx h j hj
  · have hfreq : ∃ᶠ y in 𝓝 x, g y < c := by
      rw [Filter.not_eventually] at h
      exact h.mono fun y hy => lt_of_not_ge hy
    have hB' : ∀ᶠ y in 𝓝 x, y ∈ B := hB.mem_nhds hx
    have hfreq2 : ∃ᶠ y in 𝓝 x, ‖iteratedFDeriv ℝ j f y‖ ∈ Set.Iic b :=
      (hfreq.and_eventually hB').mono fun y hy => hnear y hy.2 hy.1 j hj
    have hcont : ContinuousAt (fun y => ‖iteratedFDeriv ℝ j f y‖) x := by
      have hca : ContDiffAt ℝ 2 f x := hf.contDiffAt (hB.mem_nhds hx)
      have h2 : ContDiffAt ℝ 0 (iteratedFDeriv ℝ j f) x :=
        hca.iteratedFDeriv_right (i := j) (m := 0) (by exact_mod_cast (by omega : 0 + j ≤ 2))
      exact h2.continuousAt.norm
    exact isClosed_Iic.mem_of_frequently_of_tendsto hfreq2 hcont

end Approx
end EinsteinSmallDiameter
