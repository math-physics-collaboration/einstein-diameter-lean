import EinsteinSmallDiameter.Approx.ExtGammaMatchAux12

/-!
# `ExtGammaMatchAux13`: the hat coefficients of `ξ^♭_k`, `ι_{ξ_a}W_b` along `ghF`,
and `endReadU_of_JB`

`ξ_k^♭(D ghF e_a) = κ xiHat_k(w)_a`, `(ι_{ξ_a}W_b)(D ghF e_a') = κ iwHat_{ab}(w)_{a'}` with explicit scalar functions of `w`
(polynomials in `x(w)`, `V`, `τ`, `κ`, `α`), and their jets (`≲ |x₀|`).
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace EGM9

open Construction Existence Nil AHEndModel Models ShellReduceAux Phi1RR2 EndDefs

/-- `EndReadU` from an explicit formula for the reading and a jet bound. -/
theorem endReadU_of_JB (P : Params) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ) {k : ℕ} (fo : EndRough k)
    (F : E7 → Alt k) (B e : ℝ) (hB : 0 ≤ B) (he : 6 * B ≤ e)
    (hread : ∀ v ∈ ball (0 : E7) 1, ghReadW P n₀ north x₀ ψ₀ s fo v = F v) (hF : JB 3 (ball (0 : E7) 1) F B) :
    EndReadU P n₀ north x₀ ψ₀ s fo 3 e := by
  refine ⟨hF.1.congr (fun v hv ↦ hread v hv), ?_⟩
  have hj : ∀ i ≤ 3, ∀ v ∈ ball (0 : E7) 1,
      ‖iteratedFDeriv ℝ i (ghReadW P n₀ north x₀ ψ₀ s fo) v‖ ≤ B := by
    intro i hi v hv
    rw [iteratedFDeriv_congr_open_X1 _ isOpen_ball _ _ hread i v hv]
    exact hF.2 i hi v hv
  have := holder_of_jets_X1 hB hj
  refine this.trans (ENNReal.ofReal_le_ofReal ?_)
  norm_num; linarith

theorem read_snd' (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {k : ℕ} (fo : EndRough k) (η : C2 → C2 [⋀^Fin k]→L[ℝ] ℝ) {v : E7}
    (hv : v ∈ ball (0 : E7) 1)
    (hfo : fo (ghChartW P n₀ north x₀ ψ₀ s v) =
      (η (ghF P north x₀ ψ₀ s (wProj v))).compContinuousLinearMap (ContinuousLinearMap.snd ℝ E3 C2)) :
    ghReadW P n₀ north x₀ ψ₀ s fo v =
      s⁻¹ ^ k • (η (ghF P north x₀ ψ₀ s (wProj v))).compContinuousLinearMap (Gm P north x₀ ψ₀ s v) := by
  unfold ghReadW
  rw [fderiv_ghChartW P AH n₀ north x₀ ψ₀ s hi h hv, hfo, compCLM_comp_X1]
  rfl

/-! ### the hat coefficients -/

/-- `dx_i(e_a)` pattern: `δ_{a, i+1}`. -/
def dxh (i : Fin 3) (a : Fin 4) : ℝ := if a = i.succ then 1 else 0

/-- coefficients of `ξ_k^♭ ∘ D ghF` divided by `κ`. -/
noncomputable def xiHat (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (k : Fin 3) (w : E4) (a : Fin 4) : ℝ :=
  Vx P x₀ s w * (∑ i, Rx P x₀ s k i w * dxh i a) + kapx P x₀ s k w * thHat north (xw P x₀ s w) a

/-- coefficients of `ι_{ξ_a}W_b ∘ D ghF` divided by `κ`. -/
noncomputable def iwHat (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (a b : Fin 3) (w : E4) (c : Fin 4) : ℝ :=
  taux P x₀ s a w * dxh b c - Rx P x₀ s a b w * thHat north (xw P x₀ s w) c -
    Vx P x₀ s w * (Rx P x₀ s a (b + 1) w * dxh (b + 2) c - Rx P x₀ s a (b + 2) w * dxh (b + 1) c)

theorem Rf_ghF (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {w : E4} (hw : ‖w‖ < 1) (k i : Fin 3) :
    ExtGammaMatch.Rf k i (ghF P north x₀ ψ₀ s w) = Rx P x₀ s k i w := by
  unfold ExtGammaMatch.Rf Rx
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [xh_ghF P AH north x₀ ψ₀ s hi h hw m]

theorem Vfun_ghF (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {w : E4} (hw : ‖w‖ < 1) :
    Vfun (ghF P north x₀ ψ₀ s w) = Vx P x₀ s w := by
  unfold Vfun Vx
  rw [sqNorm_ghF' P AH north x₀ ψ₀ s hi h hw]

theorem kap_ghF (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {w : E4} (hw : ‖w‖ < 1) (k : Fin 3) :
    ExtGammaMatch.kap k (ghF P north x₀ ψ₀ s w) = kapx P x₀ s k w := by
  unfold ExtGammaMatch.kap kapx
  rw [xh_ghF P AH north x₀ ψ₀ s hi h hw k, sqNorm_ghF' P AH north x₀ ψ₀ s hi h hw]
  ring

theorem tau_ghF (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {w : E4} (hw : ‖w‖ < 1) (k : Fin 3) :
    ExtGammaMatch.tau k (ghF P north x₀ ψ₀ s w) = taux P x₀ s k w := by
  unfold ExtGammaMatch.tau taux
  rw [xh_ghF P AH north x₀ ψ₀ s hi h hw k, sqNorm_ghF' P AH north x₀ ψ₀ s hi h hw]
  ring

theorem xiL_e4 (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {w : E4} (hw : ‖w‖ < 1) (k : Fin 3) (a : Fin 4) :
    ExtGammaMatch.xiL k (ghF P north x₀ ψ₀ s w) (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w (e4 a)) =
      ghκ P s * xiHat P north x₀ s k w a := by
  rw [ExtGammaMatch.xiL_apply, Vfun_ghF P AH north x₀ ψ₀ s hi h hw, kap_ghF P AH north x₀ ψ₀ s hi h hw,
    ghF_theta_hat P AH north x₀ ψ₀ s hi h hw a]
  have hd : ∀ i : Fin 3, ExtGammaMatch.Rf k i (ghF P north x₀ ψ₀ s w) *
      dx i (ghF P north x₀ ψ₀ s w) (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w (e4 a)) =
      ghκ P s * (Rx P x₀ s k i w * dxh i a) := fun i ↦ by
    rw [ghF_dx_basis P AH north x₀ ψ₀ s hi h hw a i, Rf_ghF P AH north x₀ ψ₀ s hi h hw]
    unfold dxh; ring
  rw [Finset.sum_congr rfl (fun i _ ↦ hd i), ← Finset.mul_sum]
  unfold xiHat xw
  ring

theorem iwL_e4 (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {w : E4} (hw : ‖w‖ < 1) (a b : Fin 3) (c : Fin 4) :
    ExtGammaMatch.iwL a b (ghF P north x₀ ψ₀ s w) (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w (e4 c)) =
      ghκ P s * iwHat P north x₀ s a b w c := by
  rw [ExtGammaMatch.iwL_apply, Vfun_ghF P AH north x₀ ψ₀ s hi h hw, tau_ghF P AH north x₀ ψ₀ s hi h hw,
    ghF_theta_hat P AH north x₀ ψ₀ s hi h hw c, ghF_dx_basis P AH north x₀ ψ₀ s hi h hw c b,
    ghF_dx_basis P AH north x₀ ψ₀ s hi h hw c (b + 1), ghF_dx_basis P AH north x₀ ψ₀ s hi h hw c (b + 2),
    Rf_ghF P AH north x₀ ψ₀ s hi h hw, Rf_ghF P AH north x₀ ψ₀ s hi h hw, Rf_ghF P AH north x₀ ψ₀ s hi h hw]
  unfold iwHat dxh xw
  ring

end EGM9
end Approx
end EinsteinSmallDiameter
