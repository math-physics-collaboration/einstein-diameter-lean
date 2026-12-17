import EinsteinSmallDiameter.Existence.BlowupEquationAux2

/-!
# Helpers of `BlowupEquation.lean` (4): linearity of the `𝒟_𝖳` components in the form
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set
namespace EinsteinSmallDiameter
namespace Existence
local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem be_gaugeFun_smul (bg ζ : E7 → Alt 3) (c : ℝ) (y : E7) (Z : E7) :
    gaugeFun (M := E7) bg (fun q => opTφ (bg q) (c • ζ q)) y Z =
      c * gaugeFun (M := E7) bg (fun q => opTφ (bg q) (ζ q)) y Z := by
  have key : ∀ g : E7 → Alt 3, gaugeFun (M := E7) bg (fun q => opTφ (bg q) (g q)) y Z =
      slvGaugeAlg (bg y) Z (extDeriv (fun q => starφ (bg q) three_add_four
        (opTφ (bg q) (g q))) y) (extDeriv bg y) (g y) := fun g => by
    refine (slv_gaugeFun_eq bg g y Z).trans ?_
    have a5 : atPoint (k := 5) (TauCeti.mextDeriv (slvStarT (M := E7) bg g)) y =
        extDeriv (fun q => starφ (bg q) three_add_four (opTφ (bg q) (g q))) y :=
      be_at_mext (k := 4) (fun q => starφ (bg q) three_add_four (opTφ (bg q) (g q))) y
    have a4 : atPoint (k := 4) (TauCeti.mextDeriv (M := E7) bg) y = extDeriv bg y :=
      be_at_mext (k := 3) bg y
    rw [a5, a4]
    rfl
  rw [key, key]
  have e1 : (fun q => starφ (bg q) three_add_four (opTφ (bg q) (c • ζ q))) =
      c • (fun q => starφ (bg q) three_add_four (opTφ (bg q) (ζ q))) := by
    funext q
    show _ = c • starφ (bg q) three_add_four (opTφ (bg q) (ζ q))
    rw [slv_opTφ_smul, slv_starφ_smul]
  rw [e1, extDeriv_smul]
  exact slvGaugeAlg_smul _ _ _ _ _ _

theorem be_dT_smul (bg ζ : E7 → Alt 3) (c : ℝ) (y : E7) :
    dTComponents (M := E7) bg (fun q => c • ζ q) y = c • dTComponents (M := E7) bg ζ y := by
  unfold dTComponents
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show atPoint (k := 4) (TauCeti.mextDeriv (M := E7) (fun q => c • ζ q)) y =
      c • atPoint (k := 4) (TauCeti.mextDeriv (M := E7) ζ) y
    rw [be_at_mext (k := 3), be_at_mext (k := 3)]
    exact extDeriv_fun_smul c ζ
  · show atPoint (k := 5) (TauCeti.mextDeriv (M := E7) (fun q =>
        (fderiv ℝ Theta (bg q) (c • ζ q) : Alt 4))) y =
      c • atPoint (k := 5) (TauCeti.mextDeriv (M := E7) (fun q =>
        (fderiv ℝ Theta (bg q) (ζ q) : Alt 4))) y
    have : (fun q => (fderiv ℝ Theta (bg q) (c • ζ q) : Alt 4)) =
        fun q => c • (fderiv ℝ Theta (bg q) (ζ q) : Alt 4) := by
      funext q; rw [map_smul]
    rw [this, be_at_mext (k := 4), be_at_mext (k := 4)]
    exact extDeriv_fun_smul c _
  · show (∑ i, gaugeFun (M := E7) bg (fun q => opTφ (bg q) (c • ζ q)) y (E7.e i) •
        ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1) (E7.coord i) : Alt 1) =
      c • (∑ i, gaugeFun (M := E7) bg (fun q => opTφ (bg q) (ζ q)) y (E7.e i) •
        ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1) (E7.coord i) : Alt 1)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [be_gaugeFun_smul, smul_smul]

end Existence
end EinsteinSmallDiameter
