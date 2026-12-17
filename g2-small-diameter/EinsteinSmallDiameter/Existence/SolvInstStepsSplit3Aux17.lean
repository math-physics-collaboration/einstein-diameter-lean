import Mathlib.Analysis.Normed.Operator.Banach

/-!
# `step3_R_est`, auxiliary file 6: closed-graph lift (generic)

`LM.lift_closed`: if `ι : B → A` is injective and bounded between Banach spaces and `L : X → A` is bounded with
`L x ∈ range ι` for all `x`, then `L = ι ∘ M` with `M : X → B` bounded (closed graph theorem).
-/

namespace EinsteinSmallDiameter
namespace Existence
namespace LM

theorem lift_closed {X A B : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (ι : B →L[ℝ] A) (hι : Function.Injective ι) (L : X →L[ℝ] A) (h : ∀ x, ∃ b, ι b = L x) :
    ∃ M : X →L[ℝ] B, ∀ x, ι (M x) = L x := by
  choose M hM using h
  let Lm : X →ₗ[ℝ] B :=
    { toFun := M
      map_add' := fun p q => by
        apply hι
        rw [map_add, hM, hM, hM, map_add]
      map_smul' := fun c p => by
        apply hι
        rw [map_smul, hM, hM, map_smul]; rfl }
  have hcont : Continuous Lm := by
    refine Lm.continuous_of_seq_closed_graph (fun u x y hu hy => ?_)
    apply hι
    have h1 : Filter.Tendsto (fun n => ι (Lm (u n))) Filter.atTop (nhds (ι y)) :=
      (ι.continuous.tendsto _).comp hy
    have h2 : Filter.Tendsto (fun n => ι (Lm (u n))) Filter.atTop (nhds (L x)) := by
      have : (fun n => ι (Lm (u n))) = fun n => L (u n) := by
        funext n; exact hM (u n)
      rw [this]
      exact (L.continuous.tendsto _).comp hu
    have := tendsto_nhds_unique h1 h2
    rw [this]
    exact (hM x).symm
  exact ⟨⟨Lm, hcont⟩, fun x => hM x⟩

end LM
end Existence
end EinsteinSmallDiameter
