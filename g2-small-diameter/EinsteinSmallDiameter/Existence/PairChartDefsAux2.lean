import EinsteinSmallDiameter.Existence.PairChartDefsBase
import EinsteinSmallDiameter.Existence.PairChartDefsAux
import EinsteinSmallDiameter.Existence.SolvInstOpsAux5
import EinsteinSmallDiameter.Existence.ChartSystemSymbolAux2
import EinsteinSmallDiameter.Existence.ChartSystemFactor

open Metric Set
open scoped NNReal ENNReal Manifold ContDiff RealInnerProductSpace Topology

/-!
# Pointwise maps of `𝔻̂` and their smoothness (helpers of `PairChartDefs.lean`)

`pcE1 w : (Λ¹ × Λ⁰) → Λ³`, `(v, f) ↦ ι_{v♯}Θ(w) + f()·w`; `pcS1 w = ∗_w : Λ¹ → Λ⁶`; `pcL1 w : Λ⁴ → Λ¹`,
`μ ↦ (Z ↦ topRatio_w(ι_Z Θ(w) ∧ μ))`; `pcS7 w = ∗_w : Λ⁷ → Λ⁰`; `pcPhi w (Z₁, Z₂) = (L_w(alt Z₁), −∗_w(alt Z₂))`.
Smoothness on positive forms: `pcE1_smooth`, `pcS1_smooth`, `pcS7_smooth`, `pcPhi_smooth`.
-/

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-! ### Pointwise maps -/

theorem pcSharp_add (w : Alt 3) (a b : Alt 1) : pcSharp w (a + b) = pcSharp w a + pcSharp w b := by
  unfold pcSharp
  simp only [ContinuousAlternatingMap.add_apply, mul_add, Finset.sum_add_distrib, add_smul]

theorem pcSharp_smul (w : Alt 3) (c : ℝ) (a : Alt 1) : pcSharp w (c • a) = c • pcSharp w a := by
  unfold pcSharp
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ => by ring

/-- `v ↦ v♯` as a continuous linear map. -/
noncomputable def pcSharpL (w : Alt 3) : Alt 1 →L[ℝ] E7 :=
  LinearMap.toContinuousLinearMap
    { toFun := pcSharp w
      map_add' := pcSharp_add w
      map_smul' := fun c a => by
        simp only [RingHom.id_apply]
        exact pcSharp_smul w c a }

theorem pcSharpL_apply (w : Alt 3) (v : Alt 1) : pcSharpL w v = pcSharp w v := rfl

/-- The value of a `0`-form as a continuous linear functional. -/
noncomputable def pcEval0 : Alt 0 →L[ℝ] ℝ := ContinuousAlternatingMap.apply ℝ E7 ℝ (![] : Fin 0 → E7)

/-- `E_w(v, f) = ι_{v♯}Θ(w) + f()·w` as a continuous linear map of `(v, f)`. -/
noncomputable def pcE1 (w : Alt 3) : (Alt 1 × Alt 0) →L[ℝ] Alt 3 :=
  (pcCLL 3 (Theta w)).comp ((pcSharpL w).comp (ContinuousLinearMap.fst ℝ (Alt 1) (Alt 0))) +
    (pcEval0.comp (ContinuousLinearMap.snd ℝ (Alt 1) (Alt 0))).smulRight w

theorem pcEval0_apply (a : Alt 0) : pcEval0 a = a ![] := rfl

theorem pcE1_apply (w : Alt 3) (x : Alt 1 × Alt 0) :
    pcE1 w x = (Theta w).curryLeft (pcSharp w x.1) + (x.2 ![]) • w := by
  unfold pcE1
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', pcSharpL_apply, pcCLL_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', pcEval0_apply]

/-- `E_w(v) = ∗_w v ∈ Λ⁶`. -/
noncomputable def pcS1 (w : Alt 3) : Alt 1 →L[ℝ] Alt 6 :=
  csymConj (csymStar0 one_add_six) (frame w : E7 →L[ℝ] E7)

theorem pcS1_apply (w : Alt 3) (v : Alt 1) : pcS1 w v = starφ w one_add_six v := by
  rw [pcS1, csymConj_apply]; rfl

/-- `∗_w` on `Λ⁷ → Λ⁰`. -/
noncomputable def pcS7 (w : Alt 3) : Alt 7 →L[ℝ] Alt 0 :=
  csymConj (csymStar0 seven_add_zero) (frame w : E7 →L[ℝ] E7)

theorem pcS7_apply (w : Alt 3) (v : Alt 7) : pcS7 w v = starφ w seven_add_zero v := by
  rw [pcS7, csymConj_apply]; rfl

/-- `L_w : Λ⁴ → Λ¹`, `μ ↦ (Z ↦ topRatio_w(ι_Z Θ(w) ∧ μ))`. -/
noncomputable def pcL1 (w : Alt 3) : Alt 4 →L[ℝ] Alt 1 := sdoRatB44 w (Theta w)

theorem pcL1_apply (w : Alt 3) (μ : Alt 4) :
    pcL1 w μ = basisForm (fun Z => topRatio w
      (ContinuousAlternatingMap.wedge ((Theta w).curryLeft Z) μ : Alt 7)) := by
  have h : ∀ Z, topRatio w (ContinuousAlternatingMap.wedge ((Theta w).curryLeft Z) μ : Alt 7) =
      sdoF44 w (Theta w) μ Z := fun Z => pcF_eq w (Theta w) μ Z
  simp only [h]
  rfl

noncomputable def pcAlt6 : (E7 →L[ℝ] Alt 6) →L[ℝ] Alt 7 :=
  ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E7 ℝ

theorem pc_contDiff_Alt6 : ContDiff ℝ ∞ (fun Z : E7 →L[ℝ] Alt 6 => pcAlt6 Z) := by
  apply ContinuousLinearMap.contDiff

/-- The output map: `(Z₁, Z₂) ↦ (L_w(alt Z₁), −∗_w(alt Z₂))`. -/
noncomputable def pcPhi (w : Alt 3) (Z₁ : E7 →L[ℝ] Alt 3) (Z₂ : E7 →L[ℝ] Alt 6) : Alt 1 × Alt 0 :=
  (pcL1 w (csymAlt3 Z₁), -(pcS7 w (pcAlt6 Z₂)))

theorem pcPhi_add (w : Alt 3) (Z₁ Z₁' : E7 →L[ℝ] Alt 3) (Z₂ Z₂' : E7 →L[ℝ] Alt 6) :
    pcPhi w (Z₁ + Z₁') (Z₂ + Z₂') = pcPhi w Z₁ Z₂ + pcPhi w Z₁' Z₂' := by
  unfold pcPhi
  refine Prod.ext ?_ ?_
  · simp only [map_add, Prod.fst_add]
  · simp only [map_add, neg_add, Prod.snd_add]

theorem pcPhi_smul (w : Alt 3) (c : ℝ) (Z₁ : E7 →L[ℝ] Alt 3) (Z₂ : E7 →L[ℝ] Alt 6) :
    pcPhi w (c • Z₁) (c • Z₂) = c • pcPhi w Z₁ Z₂ := by
  unfold pcPhi
  refine Prod.ext ?_ ?_
  · simp only [map_smul, Prod.smul_fst]
  · simp only [map_smul, smul_neg, Prod.smul_snd]

theorem pcPhi_zero (w : Alt 3) : pcPhi w 0 0 = 0 := by
  unfold pcPhi
  refine Prod.ext ?_ ?_ <;> simp

/-! ### Smoothness on positive forms -/

theorem pcSharp_smooth (v : Alt 1) :
    ContDiffOn ℝ ∞ (fun w => pcSharp w v) {w : Alt 3 | IsPositive w} := by
  unfold pcSharp
  refine ContDiffOn.sum fun i _ => ?_
  have hs : ContDiffOn ℝ ∞ (fun w : Alt 3 => ∑ j, symGw w i j * v ![E7.e j])
      {w : Alt 3 | IsPositive w} :=
    ContDiffOn.sum fun j _ => (fac_symGw_smooth i j).mul contDiffOn_const
  exact hs.smul contDiffOn_const

theorem pcE1_smooth_apply (x : Alt 1 × Alt 0) :
    ContDiffOn ℝ ∞ (fun w => pcE1 w x) {w : Alt 3 | IsPositive w} := by
  have hcl : ∀ i : Fin 7, ContDiff ℝ ∞ (fun a : Alt 4 => pcCLL 3 a (E7.e i)) :=
    fun i => (sdoCLL 3).contDiff.clm_apply contDiff_const
  have hcoord : ∀ i : Fin 7, ContDiffOn ℝ ∞ (fun w => E7.coord i (pcSharp w x.1))
      {w : Alt 3 | IsPositive w} := fun i =>
    (ContinuousLinearMap.contDiff (E7.coord i)).comp_contDiffOn (pcSharp_smooth x.1)
  have h1 : ContDiffOn ℝ ∞ (fun w => ∑ i, E7.coord i (pcSharp w x.1) • pcCLL 3 (Theta w) (E7.e i))
      {w : Alt 3 | IsPositive w} :=
    ContDiffOn.sum fun i _ => (hcoord i).smul ((hcl i).comp_contDiffOn contDiffOn_Theta)
  have h2 : ContDiffOn ℝ ∞ (fun w : Alt 3 => (x.2 ![]) • w) {w : Alt 3 | IsPositive w} :=
    contDiffOn_id.const_smul (x.2 ![])
  refine (h1.add h2).congr fun w _ => ?_
  have e : (Theta w).curryLeft (pcSharp w x.1) =
      ∑ i, E7.coord i (pcSharp w x.1) • pcCLL 3 (Theta w) (E7.e i) := by
    conv_lhs => rw [E7.eq_sum_e (pcSharp w x.1)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    rfl
  rw [pcE1_apply, e]

theorem pcE1_smooth : ContDiffOn ℝ ∞ pcE1 {w : Alt 3 | IsPositive w} :=
  contDiffOn_clm_apply.2 pcE1_smooth_apply

theorem pcS1_smooth : ContDiffOn ℝ ∞ pcS1 {w : Alt 3 | IsPositive w} :=
  csym_contDiffOn_star one_add_six

theorem pcS7_smooth : ContDiffOn ℝ ∞ pcS7 {w : Alt 3 | IsPositive w} :=
  csym_contDiffOn_star seven_add_zero

theorem pcL1_eq (w : Alt 3) (μ : Alt 4) :
    pcL1 w μ = csymVec1 (fun i => sdoF44 w (Theta w) μ (E7.e i)) := by
  unfold pcL1
  rw [sdoRatB44_apply]
  unfold basisForm csymVec1
  rfl

theorem pc_comp3 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X}
    {F : Alt 3 × Alt 4 × Alt 4 → ℝ} (hF : ContDiffOn ℝ ∞ F {p | IsPositive p.1})
    {g : X → Alt 3} {μ : X → Alt 4} {Θ' : X → Alt 4}
    (h3 : ContDiffOn ℝ ∞ (fun x => (g x, Θ' x, μ x)) s)
    (hpos : ∀ x ∈ s, IsPositive (g x)) :
    ContDiffOn ℝ ∞ (fun x => F (g x, Θ' x, μ x)) s :=
  hF.comp h3 (fun x hx => hpos x hx)

theorem pcF44_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X}
    {g : X → Alt 3} {μ : X → Alt 4} (hg : ContDiffOn ℝ ∞ g s) (hμ : ContDiffOn ℝ ∞ μ s)
    (hpos : ∀ x ∈ s, IsPositive (g x)) (i : Fin 7) :
    ContDiffOn ℝ ∞ (fun x => sdoF44 (g x) (Theta (g x)) (μ x) (E7.e i)) s := by
  have hΘ : ContDiffOn ℝ ∞ (fun x => Theta (g x)) s := contDiffOn_Theta.comp hg hpos
  have h3 : ContDiffOn ℝ ∞ (fun x => (g x, Theta (g x), μ x)) s :=
    ContDiffOn.prodMk hg (ContDiffOn.prodMk hΘ hμ)
  exact pc_comp3 (F := fun p : Alt 3 × Alt 4 × Alt 4 => sdoF44 p.1 p.2.1 p.2.2 (E7.e i))
    (sdoF44_smooth i) h3 hpos

theorem pcL1_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X}
    {g : X → Alt 3} {μ : X → Alt 4} (hg : ContDiffOn ℝ ∞ g s) (hμ : ContDiffOn ℝ ∞ μ s)
    (hpos : ∀ x ∈ s, IsPositive (g x)) :
    ContDiffOn ℝ ∞ (fun x => pcL1 (g x) (μ x)) s := by
  have key := fun i => pcF44_smooth hg hμ hpos i
  exact (csymVec1_contDiffOn (P := X) (s := s)
    (c := fun i x => sdoF44 (g x) (Theta (g x)) (μ x) (E7.e i)) key).congr
    fun x _ => pcL1_eq _ _

theorem pcPhi_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X}
    {g : X → Alt 3} {Z₁ : X → (E7 →L[ℝ] Alt 3)} {Z₂ : X → (E7 →L[ℝ] Alt 6)}
    (hg : ContDiffOn ℝ ∞ g s) (h1 : ContDiffOn ℝ ∞ Z₁ s) (h2 : ContDiffOn ℝ ∞ Z₂ s)
    (hpos : ∀ x ∈ s, IsPositive (g x)) :
    ContDiffOn ℝ ∞ (fun x => pcPhi (g x) (Z₁ x) (Z₂ x)) s := by
  refine ContDiffOn.prodMk ?_ ?_
  · exact pcL1_smooth hg (csym_contDiff_Alt3.comp_contDiffOn h1) hpos
  · exact (((pcS7_smooth.comp hg hpos).clm_apply
      (pc_contDiff_Alt6.comp_contDiffOn h2))).neg

end Existence
end EinsteinSmallDiameter
