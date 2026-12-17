import EinsteinSmallDiameter.Existence.CoreStep1AuxB6

open scoped ContDiff Manifold Topology InnerProductSpace
open Set Bundle
namespace EinsteinSmallDiameter
namespace Existence
namespace CoreStep1AuxB
open Construction CoreProduct CoreFrame G2
local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)
variable (Y : CoreY)

/-- Assembly: `d*df = −prodLaplacian f`. -/
theorem codiff1_prod {f : E3 × Y.ah.Y → ℝ} (hf : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ f) (x : E3) (y : Y.ah.Y) :
    codiff1 (phiN Y) (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘₇ f)) (x, y) =
      -prodLaplacian Y (fun x y => f (x, y)) x y := by
  have h0 : codiff1 (phiN Y) (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘₇ f)) (x, y) =
      codiff1 (phiN Y) (dfF Y f) (x, y) := rfl
  rw [h0, codiff1_eq_T, cartan3 Y (kap_smooth Y hf) (x, y)]
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply]
  rw [term_12 Y hf (x, y), term_02 Y hf (x, y), term_01 Y hf (x, y), term4 Y hf x y]
  unfold prodLaplacian
  simp only [Fin.sum_univ_three]
  unfold D2
  ring

end CoreStep1AuxB
end Existence
end EinsteinSmallDiameter
