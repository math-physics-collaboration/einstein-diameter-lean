import EinsteinSmallDiameter.Existence.PackageSplit1AuxC5
import EinsteinSmallDiameter.Existence.SolvInstOpsAux5
import EinsteinSmallDiameter.Existence.PairChartNaturalAux3

/-!
# Helpers of `PackageSplit1.lean`: the Dirac coefficient `μ ↦ 𝔻(w, μ)` as a smooth operator

`ghDirW w : Alt 4 →L Alt 1` with `ghDirW w μ = pcnDirac w μ`; `ghDir w` is the same operator written through a
basis of `Alt 4` (`Σ_j μ_j • pcnDirac w b_j`), visibly smooth in `w` (no product space `Alt 3 × Alt 4`, whose
instances make the unifier slow).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory Metric Set

namespace EinsteinSmallDiameter
namespace Existence
open G2

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem gh_pcnW_add_right (a : Alt 3) (b b' : Alt 4) : pcnW a (b + b') = pcnW a b + pcnW a b' := by
  ext v; simp [pcnW]

theorem gh_pcnDirac_add (w : Alt 3) (a b : Alt 4) : pcnDirac w (a + b) = pcnDirac w a + pcnDirac w b := by
  have hfun : pcnF w (Theta w) (a + b) = fun Z => pcnF w (Theta w) a Z + pcnF w (Theta w) b Z := by
    funext Z
    unfold pcnF
    rw [gh_pcnW_add_right, pcn_topRatio_add]
  show basisForm (pcnF w (Theta w) (a + b)) = basisForm (pcnF w (Theta w) a) + basisForm (pcnF w (Theta w) b)
  rw [hfun]
  exact sdo_basisForm_add _ _

theorem gh_pcnDirac_smul (w : Alt 3) (c : ℝ) (a : Alt 4) : pcnDirac w (c • a) = c • pcnDirac w a := by
  have hfun : pcnF w (Theta w) (c • a) = fun Z => c * pcnF w (Theta w) a Z := by
    funext Z
    exact pcnF_smul_right w _ a c Z
  show basisForm (pcnF w (Theta w) (c • a)) = c • basisForm (pcnF w (Theta w) a)
  rw [hfun]
  exact sdo_basisForm_smul _ _

noncomputable def ghDirW (w : Alt 3) : Alt 4 →L[ℝ] Alt 1 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun μ => pcnDirac w μ
      map_add' := gh_pcnDirac_add w
      map_smul' := fun c a => gh_pcnDirac_smul w c a }

theorem ghDirW_apply (w : Alt 3) (μ : Alt 4) : ghDirW w μ = pcnDirac w μ := rfl

noncomputable def ghCast34 : Alt (3 + 4) →L[ℝ] Alt 7 := ContinuousLinearMap.id ℝ _

theorem ghPcnW_contDiff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → Alt 3} {g : X → Alt 4} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => pcnW (f x) (g x)) := by
  have h : ContDiff ℝ ∞ (fun x => ContinuousAlternatingMap.wedge (f x) (g x)) := hf.wedge hg
  exact ghCast34.contDiff.comp h

set_option maxRecDepth 100000 in
/-- `w ↦ 𝔻(w, ν)` is smooth on positive `w`, for fixed `ν`. -/
theorem gh_contDiffOn_pcnDirac_fixed (ν : Alt 4) :
    ContDiffOn ℝ ∞ (fun w : Alt 3 => pcnDirac w ν) {w : Alt 3 | IsPositive w} := by
  have hfun : ∀ i : Fin 7, ContDiffOn ℝ ∞ (fun w : Alt 3 => pcnF w (Theta w) ν (E7.e i))
      {w : Alt 3 | IsPositive w} := by
    intro i
    have hc : ContDiffOn ℝ ∞ (fun w : Alt 3 => pcnCurryL i (Theta w)) {w : Alt 3 | IsPositive w} :=
      (pcnCurryL i).contDiff.comp_contDiffOn contDiffOn_Theta
    have hg : ContDiff ℝ ∞ (fun a : Alt 3 => pcnW a ν) :=
      ghPcnW_contDiff contDiff_id contDiff_const
    have hw := hg.comp_contDiffOn hc
    have := sdo_contDiffOn_topRatioG (f := fun w : Alt 3 => w)
      (g := (fun a : Alt 3 => pcnW a ν) ∘ (fun w : Alt 3 => pcnCurryL i (Theta w)))
      contDiff_id.contDiffOn hw (fun w hw => hw)
    refine this.congr (fun w _ => ?_)
    show topRatio w (pcnW (pcnCurryL i (Theta w)) ν) = _
    simp only [pcnCurryL_apply, Function.comp_apply]
  have hsum : ContDiffOn ℝ ∞ (fun w : Alt 3 => ∑ i : Fin 7, pcnF w (Theta w) ν (E7.e i) •
      ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1) (E7.coord i)) {w : Alt 3 | IsPositive w} :=
    by
      refine ContDiffOn.sum (fun i _ => ?_)
      have h1 := (ContinuousLinearMap.toSpanSingleton ℝ (ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ
        (0 : Fin 1) (E7.coord i))).contDiff.comp_contDiffOn (hfun i)
      exact h1.congr (fun w _ => rfl)
  exact hsum.congr (fun w _ => rfl)

/-- `ghDir`: the operator through a basis of `Alt 4`. -/
noncomputable def ghDir (w : Alt 3) : Alt 4 →L[ℝ] Alt 1 :=
  ∑ j, (StrongDual.smulRightL ℝ (Alt 4) (Alt 1)
    (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ (Alt 4)).coord j)))
    (pcnDirac w (Module.finBasis ℝ (Alt 4) j))

theorem gh_Dir_eq (w : Alt 3) : ghDir w = ghDirW w := by
  ext μ : 1
  have h1 : ghDir w μ = ∑ j, ((Module.finBasis ℝ (Alt 4)).coord j μ) •
      pcnDirac w (Module.finBasis ℝ (Alt 4) j) := by
    simp [ghDir]
  rw [h1, ghDirW_apply]
  conv_rhs => rw [← (Module.finBasis ℝ (Alt 4)).sum_repr μ]
  have : ∀ (a : Alt 4), pcnDirac w a = ghDirW w a := fun a => rfl
  rw [this, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]
  rfl

theorem gh_contDiffOn_Dir : ContDiffOn ℝ ∞ ghDir {w : Alt 3 | IsPositive w} := by
  have hsum : ContDiffOn ℝ ∞ (fun w : Alt 3 => ∑ j, (StrongDual.smulRightL ℝ (Alt 4) (Alt 1)
      (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ (Alt 4)).coord j)))
      (pcnDirac w (Module.finBasis ℝ (Alt 4) j))) {w : Alt 3 | IsPositive w} := by
    refine ContDiffOn.sum (fun j _ => ?_)
    exact (ContinuousLinearMap.contDiff _).comp_contDiffOn (gh_contDiffOn_pcnDirac_fixed _)
  exact hsum

end Existence
end EinsteinSmallDiameter
