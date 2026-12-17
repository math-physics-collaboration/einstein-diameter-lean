import EinsteinSmallDiameter.G2.E7Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.Holder
import TauCeti.Topology.ContinuousMap.Ascoli
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# Generic statement for the existence theorem: Arzelà–Ascoli in C¹

-/

open MeasureTheory Metric Filter Set
open scoped NNReal ENNReal Topology RealInnerProductSpace

namespace EinsteinSmallDiameter
namespace Existence

/-- **Node U5 (Arzelà-Ascoli in `C¹`).** A sequence of `C¹` maps `u n : ℝ⁷ → F` (`F`
finite-dimensional) on an open set `U` which is bounded in `C^{1,α}(K)` on every compact `K ⊆ U`
(sup of `u`, sup of `Du`, and `α`-Hölder constant of `Du` on `K`, uniformly in `n`) has a
subsequence converging, together with its derivative, locally uniformly on `U`; the limit is `C¹`
on `U` and its derivative is the limit of the derivatives.
Proof: Arzelà-Ascoli (`BoundedContinuousFunction.arzela_ascoli`) on an exhaustion by compact sets,
diagonal subsequence, then `hasFDerivAt_of_tendstoLocallyUniformlyOn` on balls.
Actual proof: equicontinuity of the pair `(u n, fderiv (u n))` on `U` (Lipschitz bound from the
derivative bound on a ball, plus the Hölder bound), then Tau Ceti's
`exists_strictMono_tendstoLocallyUniformlyOn_of_equicontinuousOn` on the pair, then
`hasFDerivAt_of_tendstoLocallyUniformlyOn`. -/
theorem exists_subseq_tendsto_C1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {U : Set E7} (hU : IsOpen U) {α : ℝ≥0} (hα : 0 < α)
    (u : ℕ → E7 → F) (hu : ∀ n, ContDiffOn ℝ 1 (u n) U)
    (hbd : ∀ K ⊆ U, IsCompact K → ∃ C : ℝ≥0, ∀ n,
      (∀ x ∈ K, ‖u n x‖ ≤ C ∧ ‖fderiv ℝ (u n) x‖ ≤ C) ∧
        HolderOnWith C α (fderiv ℝ (u n)) K) :
    ∃ (φ : ℕ → ℕ) (v : E7 → F), StrictMono φ ∧ ContDiffOn ℝ 1 v U ∧
      TendstoLocallyUniformlyOn (fun n => u (φ n)) v atTop U ∧
      TendstoLocallyUniformlyOn (fun n => fderiv ℝ (u (φ n))) (fderiv ℝ v) atTop U := by
  have hdiff : ∀ n, ∀ x ∈ U, DifferentiableAt ℝ (u n) x := fun n x hx =>
    ((hu n).differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)
  set g : ℕ → E7 → F × (E7 →L[ℝ] F) := fun n x => (u n x, fderiv ℝ (u n) x) with hg
  have hequi : EquicontinuousOn g U := by
    intro x hx
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hU x hx
    have hKU : closedBall x (ρ/2) ⊆ U := (closedBall_subset_ball (by linarith)).trans hball
    obtain ⟨C, hC⟩ := hbd _ hKU (isCompact_closedBall _ _)
    refine (Metric.equicontinuousAt_of_continuity_modulus
      (fun y => (C:ℝ) * dist x y + C * dist x y ^ (α:ℝ)) ?_ g ?_).equicontinuousWithinAt U
    · have h1 : Continuous fun y => (C:ℝ) * dist x y + C * dist x y ^ (α:ℝ) :=
        (continuous_const.mul (continuous_const.dist continuous_id)).add
          (continuous_const.mul ((continuous_const.dist continuous_id).rpow_const
            fun _ => Or.inr α.coe_nonneg))
      simpa [Real.zero_rpow (NNReal.coe_pos.2 hα).ne'] using h1.tendsto x
    · filter_upwards [ball_mem_nhds x (half_pos hρ)] with y hy n
      have hxK : x ∈ closedBall x (ρ/2) := mem_closedBall_self (by linarith)
      have hyK : y ∈ closedBall x (ρ/2) := ball_subset_closedBall hy
      have hlip : LipschitzOnWith C (u n) (closedBall x (ρ/2)) :=
        (convex_closedBall x (ρ/2)).lipschitzOnWith_of_nnNorm_fderiv_le
          (fun z hz => hdiff n z (hKU hz))
          (fun z hz => by rw [← NNReal.coe_le_coe, coe_nnNorm]; exact ((hC n).1 z (hKU hz |> fun _ => hz)).2)
      have h1 := hlip.dist_le_mul x hxK y hyK
      have h2 := (hC n).2.dist_le hxK hyK
      simp only [hg, Prod.dist_eq]
      refine max_le ?_ ?_
      · have : (0:ℝ) ≤ C * dist x y ^ (α:ℝ) := by positivity
        linarith
      · have : (0:ℝ) ≤ C * dist x y := by positivity
        linarith
  have hpt : ∀ x ∈ U, ∃ Q, IsCompact Q ∧ ∀ n, g n x ∈ Q := by
    intro x hx
    obtain ⟨C, hC⟩ := hbd {x} (singleton_subset_iff.2 hx) isCompact_singleton
    refine ⟨closedBall 0 C, isCompact_closedBall _ _, fun n => ?_⟩
    have := (hC n).1 x rfl
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le this.1 this.2
  obtain ⟨φ, hφ, w, hwc, hw⟩ :=
    TauCeti.exists_strictMono_tendstoLocallyUniformlyOn_of_equicontinuousOn hU hequi hpt
  have h1 : TendstoLocallyUniformlyOn (fun n => u (φ n)) (fun x => (w x).1) atTop U :=
    uniformContinuous_fst.comp_tendstoLocallyUniformlyOn hw
  have h2 : TendstoLocallyUniformlyOn (fun n => fderiv ℝ (u (φ n))) (fun x => (w x).2) atTop U :=
    uniformContinuous_snd.comp_tendstoLocallyUniformlyOn hw
  have hfd : ∀ x ∈ U, HasFDerivAt (fun x => (w x).1) (w x).2 x := fun x hx =>
    hasFDerivAt_of_tendstoLocallyUniformlyOn hU h2
      (fun n y hy => (hdiff (φ n) y hy).hasFDerivAt) (fun y hy => h1.tendsto_at hy) hx
  have heq : ∀ x ∈ U, fderiv ℝ (fun x => (w x).1) x = (w x).2 := fun x hx => (hfd x hx).fderiv
  refine ⟨φ, fun x => (w x).1, hφ, ?_, h1, ?_⟩
  · have : (1 : WithTop ℕ∞) = 0 + 1 := by norm_num
    rw [this, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun x hx => (hfd x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact (continuous_snd.comp_continuousOn hwc).congr (fun x hx => heq x hx)
  · exact h2.congr_right (fun x hx => (heq x hx).symm)

end Existence
end EinsteinSmallDiameter
