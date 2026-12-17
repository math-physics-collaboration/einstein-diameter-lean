import EinsteinSmallDiameter.Approx.ShellBoundsLeavesDefs
import EinsteinSmallDiameter.Approx.ShellReduce
import EinsteinSmallDiameter.Approx.ShellReduceAux2
import EinsteinSmallDiameter.Approx.ShellReduceAux7
import EinsteinSmallDiameter.Approx.ShellReduceAux5

/-!
# Aux4 of `ShellBoundsLeavesTube`: jet-bound calculus for `holderENormOn`

Generic lemmas used by the near case of `sblu_tube_pointRef'`:
`sbluC_holder_smul` (constant multiple), `sbluC_holder_add` (sum), `sbluC_holder_mul` (a scalar function times a form),
`sbluC_holder_zero`.
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil ShellReduceAux ShellReduceAux7 ShellReduceAux5

/-- Constant multiple. -/
theorem sbluC_holder_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : E7 → V} {j : ℕ} {B : ℝ}
    (hB : 0 ≤ B) (hcd : ContDiffOn ℝ j f (ball (0 : E7) 1))
    (h : holderENormOn j 0 (ball (0 : E7) 1) f ≤ ENNReal.ofReal B) (c : ℝ) :
    holderENormOn j 0 (ball (0 : E7) 1) (fun y ↦ c • f y) ≤ ENNReal.ofReal ((j + 3) * (|c| * B)) := by
  have h1 := jb_of_holder_gen hB hcd h
  have h2 := h1.smul_const (isOpen_ball) c
  exact holder_of_jets (mul_nonneg (abs_nonneg _) hB) h2.2

/-- Sum. -/
theorem sbluC_holder_add {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : E7 → V} {j : ℕ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : ContDiffOn ℝ j f (ball (0 : E7) 1))
    (hg : ContDiffOn ℝ j g (ball (0 : E7) 1))
    (h1 : holderENormOn j 0 (ball (0 : E7) 1) f ≤ ENNReal.ofReal a)
    (h2 : holderENormOn j 0 (ball (0 : E7) 1) g ≤ ENNReal.ofReal b) :
    holderENormOn j 0 (ball (0 : E7) 1) (fun y ↦ f y + g y) ≤ ENNReal.ofReal ((j + 3) * (a + b)) := by
  have := (jb_of_holder_gen ha hf h1).add isOpen_ball (jb_of_holder_gen hb hg h2)
  exact holder_of_jets (add_nonneg ha hb) this.2

/-- A scalar function (jets `≤ c₁`) times a form (`Hölder ≤ b`). -/
theorem sbluC_holder_mul {k j : ℕ} {f : E7 → ℝ} {g : E7 → Alt k} {c₁ b : ℝ} (hc : 0 ≤ c₁) (hb : 0 ≤ b)
    (hf : ContDiffOn ℝ j f (ball (0 : E7) 1)) (hfj : ∀ i ≤ j, ∀ x ∈ ball (0 : E7) 1, ‖iteratedFDeriv ℝ i f x‖ ≤ c₁)
    (hg : ContDiffOn ℝ j g (ball (0 : E7) 1))
    (h : holderENormOn j 0 (ball (0 : E7) 1) g ≤ ENNReal.ofReal b) :
    holderENormOn j 0 (ball (0 : E7) 1) (fun y ↦ f y • g y) ≤ ENNReal.ofReal ((j + 3) * (2 ^ j * c₁ * b)) := by
  have h1 : JB j (ball (0 : E7) 1) f c₁ := ⟨hf, hfj⟩
  have h2 := jb_of_holder_gen hb hg h
  have h3 := h1.bilin isOpen_ball hc hb (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Alt k →L[ℝ] Alt k) h2
  have hn : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Alt k →L[ℝ] Alt k)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_lsmul_le
  have h4 : JB j (ball (0 : E7) 1) (fun y ↦ f y • g y) (2 ^ j * c₁ * b) := by
    refine ⟨h3.1, fun i hi x hx ↦ (h3.2 i hi x hx).trans ?_⟩
    have : 0 ≤ (2:ℝ) ^ j * c₁ * b := by positivity
    nlinarith [norm_nonneg (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Alt k →L[ℝ] Alt k)]
  exact holder_of_jets (by positivity) h4.2

end Approx
end EinsteinSmallDiameter
