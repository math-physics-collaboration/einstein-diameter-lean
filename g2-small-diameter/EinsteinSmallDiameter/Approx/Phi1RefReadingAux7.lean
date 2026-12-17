import EinsteinSmallDiameter.Approx.Phi1RefReadingAux5
import EinsteinSmallDiameter.Approx.ShellReduceAux4

/-!
# Phi1RefReadingAux7: jet tools for the explicit scaled readings (compact part)

`JB` of linear images (`wedgeL`, `wedgeR`), of scalar multiples by a function (`lsmul`), and of the scalar `-(c t²)`.
(The wedge as a bilinear map `Alt k →L Alt l →L Alt (k+l)` has no usable operator norm in this project
(instance problem for `E7`); only the left/right wedge with a FIXED form and `lsmul` are used.)
-/

open scoped ContDiff Manifold ENNReal NNReal
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace Phi1RR2

open Construction Existence Nil AHEndModel Models ShellReduceAux

theorem jb_clm_ball_gen {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E7 →L[ℝ] F) :
    JB 3 (ball (0 : E7) 1) (fun p ↦ L p) ‖L‖ := by
  have h1 : JB 2 (ball (0 : E7) 1) (_root_.fderiv ℝ (fun p : E7 ↦ L p)) ‖L‖ := by
    have : (_root_.fderiv ℝ (fun p : E7 ↦ L p)) = fun _ ↦ L := funext fun x ↦ L.fderiv
    rw [this]
    exact JB.const _ L
  have h2 := JB.of_fderiv (n := 2) isOpen_ball (f := fun p : E7 ↦ L p) (c := ‖L‖) (c₀ := ‖L‖)
    (L.contDiff.contDiffOn) (fun x hx ↦ by
      have : ‖x‖ < 1 := by simpa using hx
      calc ‖L x‖ ≤ ‖L‖ * ‖x‖ := L.le_opNorm x
        _ ≤ ‖L‖ * 1 := by gcongr
        _ = ‖L‖ := mul_one _) h1
  simpa using h2

/-- the scalar `p ↦ -(c p²)` has jets `≤ c0 ‖coord 2‖` for `|c| ≤ c0`. -/
theorem jb_kfun (c0 c : ℝ) (hc : |c| ≤ c0) :
    JB 3 (ball (0 : E7) 1) (fun p : E7 ↦ -(c * E7.coord 2 p)) (c0 * ‖E7.coord 2‖) := by
  have hco : JB 3 (ball (0 : E7) 1) (fun p : E7 ↦ E7.coord 2 p) ‖E7.coord 2‖ := jb_clm_ball_gen _
  have h1 := hco.smul_const isOpen_ball (-c)
  refine (h1.mono le_rfl ?_).congr isOpen_ball (fun p _ ↦ ?_)
  · rw [abs_neg]
    exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)
  · simp

/-- `JB` of a linear image `p ↦ L (f p)` with `L : Alt l →L Alt m`. -/
theorem jb_img {l m : ℕ} (L : Alt l →L[ℝ] Alt m) {f : E7 → Alt l} {B : ℝ}
    (hf : JB 3 (ball (0 : E7) 1) f B) : JB 3 (ball (0 : E7) 1) (fun p ↦ L (f p)) (‖L‖ * B) :=
  hf.clm isOpen_ball L

/-- `JB` of a product of a scalar function with an `Alt`-valued function. -/
theorem jb_smulfun {m : ℕ} {k : E7 → ℝ} {X : E7 → Alt m} {Bk BX : ℝ} (hBk : 0 ≤ Bk) (hBX : 0 ≤ BX)
    (hk : JB 3 (ball (0 : E7) 1) k Bk) (hX : JB 3 (ball (0 : E7) 1) X BX) :
    JB 3 (ball (0 : E7) 1) (fun p ↦ k p • X p)
      (‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Alt m →L[ℝ] Alt m)‖ * 2 ^ 3 * Bk * BX) :=
  JB.bilin isOpen_ball hBk hBX (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Alt m →L[ℝ] Alt m) hk hX

end Phi1RR2
end Approx
end EinsteinSmallDiameter
