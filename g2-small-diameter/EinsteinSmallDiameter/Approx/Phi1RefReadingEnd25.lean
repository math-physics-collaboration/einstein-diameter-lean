import EinsteinSmallDiameter.Approx.Phi1RefReadingEnd24

/-!
# Phi1RefReadingEnd25: matching — the difference `W_j − WT_j` reads as the error `Q_j`, explicit decay
* `alt2_expand`, `YendWT_eq`: for `IsTNTriple WT` and `|z|² > 2R₁`: `κ⁻² WT_j(D fEnd e_a, D fEnd e_b) = Mainab`;
* `jb_Qab_explicit`: `JB 3` bound of `Q_{jab}` of the form `1024 ‖mul‖² cE G²` (explicit in `r = |x₀|`, `κ`);
* `error_universal_r`, `error_small`: `cE G² ≤ η/r²` for `r ≥ R₀(η)`.
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric Bundle Topology

namespace EinsteinSmallDiameter
namespace Approx
namespace Phi1RR2

open Construction Existence Nil AHEndModel Models ShellReduceAux CoreFrame AHEndAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem alt2_contract (AH : AtiyahHitchinData) (z : C2) (A : (TangentSpace 𝓘₄ (AH.endMap z))[⋀^Fin 2]→L[ℝ] ℝ)
    (v : C2) (u : TangentSpace 𝓘₄ (AH.endMap z)) :
    A (Matrix.vecCons (mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z v) ![u]) =
      ∑ b : Fin 4, ucoord b v * A (Matrix.vecCons (mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z (basis b)) ![u]) := by
  have e1 : ∀ x : TangentSpace 𝓘₄ (AH.endMap z), A (Matrix.vecCons x ![u]) =
      (ContinuousAlternatingMap.curryLeft A x) ![u] := fun x =>
    (ContinuousAlternatingMap.curryLeft_apply_apply _ x ![u]).symm
  rw [e1, Phi1Bounds.mfderiv_expand AH z v]
  simp only [map_sum, map_smul, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [e1]

theorem alt2_expand (AH : AtiyahHitchinData) (z : C2) (A : (TangentSpace 𝓘₄ (AH.endMap z))[⋀^Fin 2]→L[ℝ] ℝ)
    (v v' : C2) :
    A ![mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z v, mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z v'] =
      ∑ c : Fin 4, ∑ d : Fin 4, ucoord c v * ucoord d v' *
        A ![mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z (basis c), mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z (basis d)] := by
  have h1 := alt2_contract AH z A v (mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z v')
  have h1' : A ![mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z v, mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z v'] =
      ∑ c : Fin 4, ucoord c v * A ![mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z (basis c),
        mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z v'] := h1
  rw [h1']
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have h2 := alt2_contract AH z A v' (mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z (basis c))
  have h2' : A ![mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z v', mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z (basis c)] =
      ∑ d : Fin 4, ucoord d v' * A ![mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z (basis d),
        mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z (basis c)] := h2
  have h3 := Existence.alt2_swap A (mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z (basis c))
    (mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z v')
  rw [show A ![mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z (basis c), mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z v'] =
    - A ![mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z v', mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z (basis c)]
    by linarith [h3], h2', mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have h4 := Existence.alt2_swap A (mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z (basis c))
    (mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z (basis d))
  rw [show A ![mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z (basis d), mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z (basis c)] =
    - A ![mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z (basis c), mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z (basis d)]
    by linarith [h4]]
  ring

theorem YendWT_eq (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) (WT : Fin 3 → TauCeti.RoughForm 𝓘₄ AH.Y ℝ 2) (hWT : IsTNTriple AH WT)
    {w : E4} (hw : ‖w‖ < 1) (h2R : 2 * AH.R₁ < sqNorm (ghF P north x₀ ψ₀ s w)) (j : Fin 3) (a b : Fin 4) :
    (ghκ P s)⁻¹ ^ 2 * WT j (fEnd P AH north x₀ ψ₀ s w)
        ![mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) w (e4 a), mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) w (e4 b)] =
      Mainab P north x₀ ψ₀ s j a b w := by
  rw [fEnd_mfderiv_w P AH north x₀ ψ₀ s hi h hw]
  show (ghκ P s)⁻¹ ^ 2 * WT j (AH.endMap (ghF P north x₀ ψ₀ s w))
    ![mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap (ghF P north x₀ ψ₀ s w) (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w (e4 a)),
      mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap (ghF P north x₀ ψ₀ s w) (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w (e4 b))] = _
  rw [alt2_expand AH _ (WT j (AH.endMap (ghF P north x₀ ψ₀ s w)))]
  have hTN : ∀ c d : Fin 4, WT j (AH.endMap (ghF P north x₀ ψ₀ s w))
      ![mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap (ghF P north x₀ ψ₀ s w) (basis c),
        mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap (ghF P north x₀ ψ₀ s w) (basis d)] =
      WTN j (ghF P north x₀ ψ₀ s w) (basis c) (basis d) := fun c d ↦ hWT.2 j _ h2R c d
  simp only [hTN]
  rw [← WTN_expand]
  exact main_ab P AH north x₀ ψ₀ s hi h hw j a b

end Phi1RR2
end Approx
end EinsteinSmallDiameter
