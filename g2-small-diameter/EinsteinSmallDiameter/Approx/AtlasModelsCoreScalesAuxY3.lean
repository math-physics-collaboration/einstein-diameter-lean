import EinsteinSmallDiameter.Approx.AtlasModelsCoreScalesAuxY2
import EinsteinSmallDiameter.Approx.AtlasCptAux11

/-!
# `exists_goodChartY`, helper 3: squashing

`goodChartY_of_pre`: if every `y` has a `PreGood AH C` chart `G y`, then `chartY y := G y ∘ sqBall 1` satisfies
`GoodChartY AH C` (`sqBall 1` is the identity on `closedBall 0 1`, smooth, with values in `closedBall 0 (3/2) ⊆ ball 0 2`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace CoreChartY

open Construction Existence Nil Phi1RR2 ShellReduceAux

local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem inner_point_congr (AH : AtiyahHitchinData) {p q : AH.Y} (hpq : p = q) (x y : E4) :
    @inner ℝ (TangentSpace 𝓘₄ p) _ x y = @inner ℝ (TangentSpace 𝓘₄ q) _ x y := by
  subst hpq; rfl

theorem W_point_congr (AH : AtiyahHitchinData) (i : Fin 3) {p q : AH.Y} (hpq : p = q) (x y : E4) :
    (AH.W i).val p ![x, y] = (AH.W i).val q ![x, y] := by
  subst hpq; rfl

theorem norm_point_congr (AH : AtiyahHitchinData) {p q : AH.Y} (hpq : p = q) (x : E4) :
    @norm (TangentSpace 𝓘₄ p) _ x = @norm (TangentSpace 𝓘₄ q) _ x := by
  subst hpq; rfl

theorem gread_congr (AH : AtiyahHitchinData) (f₁ f : E4 → AH.Y) (v : E4) (h : f₁ =ᶠ[𝓝 v] f) :
    greadG AH f₁ v = greadG AH f v := by
  have hv : f₁ v = f v := h.eq_of_nhds
  have hd : mfderiv 𝓘₄ 𝓘₄ f₁ v = mfderiv 𝓘₄ 𝓘₄ f v := h.mfderiv_eq
  funext a b
  have hx : (mfderiv 𝓘₄ 𝓘₄ f₁ v (basisE4 a) : E4) = mfderiv 𝓘₄ 𝓘₄ f v (basisE4 a) := by rw [hd]; rfl
  have hy : (mfderiv 𝓘₄ 𝓘₄ f₁ v (basisE4 b) : E4) = mfderiv 𝓘₄ 𝓘₄ f v (basisE4 b) := by rw [hd]; rfl
  show @inner ℝ (TangentSpace 𝓘₄ (f₁ v)) _ (mfderiv 𝓘₄ 𝓘₄ f₁ v (basisE4 a) : E4) (mfderiv 𝓘₄ 𝓘₄ f₁ v (basisE4 b) : E4) =
    @inner ℝ (TangentSpace 𝓘₄ (f v)) _ (mfderiv 𝓘₄ 𝓘₄ f v (basisE4 a) : E4) (mfderiv 𝓘₄ 𝓘₄ f v (basisE4 b) : E4)
  refine (inner_point_congr AH hv _ _).trans ?_
  rw [hx, hy]

theorem wread_congr (AH : AtiyahHitchinData) (f₁ f : E4 → AH.Y) (i : Fin 3) (v : E4) (h : f₁ =ᶠ[𝓝 v] f) :
    cptWReadG AH f₁ i v = cptWReadG AH f i v := by
  have hv : f₁ v = f v := h.eq_of_nhds
  have hd : mfderiv 𝓘₄ 𝓘₄ f₁ v = mfderiv 𝓘₄ 𝓘₄ f v := h.mfderiv_eq
  funext a b
  have hx : (mfderiv 𝓘₄ 𝓘₄ f₁ v (basisE4 a) : E4) = mfderiv 𝓘₄ 𝓘₄ f v (basisE4 a) := by rw [hd]; rfl
  have hy : (mfderiv 𝓘₄ 𝓘₄ f₁ v (basisE4 b) : E4) = mfderiv 𝓘₄ 𝓘₄ f v (basisE4 b) := by rw [hd]; rfl
  show (AH.W i).val (f₁ v) ![(mfderiv 𝓘₄ 𝓘₄ f₁ v (basisE4 a) : E4), (mfderiv 𝓘₄ 𝓘₄ f₁ v (basisE4 b) : E4)] =
    (AH.W i).val (f v) ![(mfderiv 𝓘₄ 𝓘₄ f v (basisE4 a) : E4), (mfderiv 𝓘₄ 𝓘₄ f v (basisE4 b) : E4)]
  refine (W_point_congr AH i hv _ _).trans ?_
  rw [hx, hy]

/-- Squashing the `PreGood` charts gives a good atlas. -/
theorem goodChartY_of_pre (AH : AtiyahHitchinData) {C : ℝ} (h : ∀ y : AH.Y, ∃ G : E4 → AH.Y, PreGood AH C G y) :
    ∃ chartY : AH.Y → E4 → AH.Y, GoodChartY AH C chartY := by
  choose G hG using h
  refine ⟨fun y w => G y (sqBall (1 : ℝ) w), ?_⟩
  have hS : ContDiff ℝ ∞ (fun v : E4 => sqBall (1 : ℝ) v) := acpt_sqBall_contDiff 1
  have hSn : ∀ v : E4, sqBall (1 : ℝ) v ∈ ball (0 : E4) 2 := fun v => by
    have := acpt_sqBall_norm_le (r := (1 : ℝ)) one_pos v
    rw [mem_ball_zero_iff]; linarith
  have heq : ∀ y, ∀ w ∈ ball (0 : E4) 1,
      (fun v => G y (sqBall (1 : ℝ) v)) =ᶠ[𝓝 w] G y := fun y w hw =>
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) (fun v hv => by
      show G y (sqBall (1 : ℝ) v) = G y v
      rw [acpt_sqBall_eq one_pos (by simpa using (mem_ball_zero_iff.1 hv).le)])
  have hpt : ∀ y, ∀ w ∈ ball (0 : E4) 1, G y (sqBall (1 : ℝ) w) = G y w := fun y w hw =>
    (heq y w hw).eq_of_nhds
  refine ⟨fun y => ?_, fun y => ?_, fun y => ?_, fun y w hw u => ?_, fun y w => ?_, fun y j hj w hw => ?_,
    fun y i j hj w hw => ?_, fun y j hj1 hj3 w hw => ?_⟩
  · exact contMDiffOn_univ.1 ((hG y).2.1.comp hS.contMDiff.contMDiffOn (fun v _ => hSn v))
  · show G y (sqBall (1 : ℝ) 0) = y
    rw [acpt_sqBall_zero]; exact (hG y).2.2.1
  · have h0 : (0 : E4) ∈ ball (0 : E4) 1 := mem_ball_self one_pos
    show (mfderiv 𝓘₄ 𝓘₄ (fun v => G y (sqBall (1 : ℝ) v)) 0).IsInvertible
    rw [(heq y 0 h0).mfderiv_eq]
    exact (hG y).2.2.2.1
  · have hd : mfderiv 𝓘₄ 𝓘₄ (fun v => G y (sqBall (1 : ℝ) v)) w = mfderiv 𝓘₄ 𝓘₄ (G y) w :=
      (heq y w hw).mfderiv_eq
    have hn : ‖mfderiv 𝓘₄ 𝓘₄ (fun v => G y (sqBall (1 : ℝ) v)) w u‖ = ‖mfderiv 𝓘₄ 𝓘₄ (G y) w u‖ := by
      have h1 := norm_point_congr AH (hpt y w hw) (mfderiv 𝓘₄ 𝓘₄ (fun v => G y (sqBall (1 : ℝ) v)) w u : E4)
      have h2 : (mfderiv 𝓘₄ 𝓘₄ (fun v => G y (sqBall (1 : ℝ) v)) w u : E4) = mfderiv 𝓘₄ 𝓘₄ (G y) w u := by
        rw [hd]; rfl
      exact h1.trans (by rw [h2])
    rw [hn]
    exact (hG y).2.2.2.2.1 w hw u
  · exact (hG y).2.2.2.2.2.1 _ (hSn w)
  · have e : chartGRead AH (fun y w => G y (sqBall (1 : ℝ) w)) y = greadG AH (fun v => G y (sqBall (1 : ℝ) v)) := rfl
    rw [e, iter_congr_ball (g := greadG AH (G y)) (fun v hv => gread_congr AH _ _ v (heq y v hv)) j hw]
    exact (hG y).2.2.2.2.2.2.1 j hj w hw
  · have e : chartWRead AH (fun y w => G y (sqBall (1 : ℝ) w)) i y =
        cptWReadG AH (fun v => G y (sqBall (1 : ℝ) v)) i := rfl
    rw [e, iter_congr_ball (g := cptWReadG AH (G y) i) (fun v hv => wread_congr AH _ _ i v (heq y v hv)) j hw]
    exact (hG y).2.2.2.2.2.2.2.1 i j hj w hw
  · have e : (fun w => hHat AH (AH.r ((fun y w => G y (sqBall (1 : ℝ) w)) y w))) =
        fun w => hHat AH (AH.r (G y (sqBall (1 : ℝ) w))) := rfl
    rw [e, iter_congr_ball (g := fun w => hHat AH (AH.r (G y w))) (fun v hv => by simp only [hpt y v hv]) j hw]
    exact (hG y).2.2.2.2.2.2.2.2 j hj1 hj3 w hw

end CoreChartY
end Approx
end EinsteinSmallDiameter
