import EinsteinSmallDiameter.Existence.PairChartNaturalAux3
import EinsteinSmallDiameter.Existence.PackageSplit1Aux
import EinsteinSmallDiameter.Existence.SpacesFlat

/-!
# Helpers of `PackageSplit1.lean`: `muGen` and `diracForm` are linear

`muGen φ V u = d(pcnEo φ V♭ u)` with `pcnEo` a `C¹` form when `V♭`, `u` are `C¹`
(`pcn_isSmoothForm_E`), so `mextDeriv_add` applies.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory
open scoped RealInnerProductSpace

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

section GH
variable {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] [T2Space M] [IsManifold 𝓘₇ ∞ M]

theorem gh_pcSharp_pcFlat (w : Alt 3) (V : E7) : pcSharp w (pcFlat w V) = V := by
  set F : E7 ≃L[ℝ] E7 := frame w with hF
  have key : ∀ i, E7.coord i (pcSharp w (pcFlat w V)) = E7.coord i V := by
    intro i
    have h1 : ∀ j, (pcFlat w V) ![E7.e j] = ⟪F V, F (E7.e j)⟫ := by
      intro j
      simp [pcFlat, hF]
    unfold pcSharp
    simp only [map_sum, map_smul, E7.coord_e, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, h1]
    simp only [symGw, ← hF]
    have h2 : ∀ l, ∑ j, E7.coord j (F.symm (E7.e l)) * ⟪F V, F (E7.e j)⟫ = E7.coord l (F V) := by
      intro l
      have : F.symm (E7.e l) = ∑ j, E7.coord j (F.symm (E7.e l)) • E7.e j := E7.eq_sum_e _
      have h3 : ⟪F V, E7.e l⟫ = ∑ j, E7.coord j (F.symm (E7.e l)) * ⟪F V, F (E7.e j)⟫ := by
        conv_lhs => rw [← F.apply_symm_apply (E7.e l), this]
        simp [map_sum, inner_sum, inner_smul_right]
      rw [← h3, E7.inner_e_right]
    calc ∑ j, (∑ l, E7.coord i (F.symm (E7.e l)) * E7.coord j (F.symm (E7.e l))) * ⟪F V, F (E7.e j)⟫
        = ∑ l, E7.coord i (F.symm (E7.e l)) * ∑ j, E7.coord j (F.symm (E7.e l)) * ⟪F V, F (E7.e j)⟫ := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ l, E7.coord i (F.symm (E7.e l)) * E7.coord l (F V) := by simp only [h2]
      _ = E7.coord i V := by
          have := congrArg (fun u => E7.coord i (F.symm u)) (E7.eq_sum_e (F V))
          simp only [map_sum, map_smul, smul_eq_mul, F.symm_apply_apply] at this
          rw [this]
          exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  exact E7.ext key


/-- The integrand of `muGen`. -/
theorem gh_F_eq (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (V : (x : M) → TangentSpace 𝓘₇ x) (u : M → ℝ) :
    pcnEo φ (flatφ φ V) (TauCeti.RoughForm.ofFunction 𝓘₇ u) =
      (fun x => atPoint (k := 3) (TauCeti.RoughForm.interior V (fun y => (Theta (φ y) : Alt 4))) x +
        u x • atPoint φ x) := by
  have e : (fun y => pcSharp (atPoint (k := 3) φ y) (atPoint (k := 1) (flatφ φ V) y)) = V :=
    funext fun y => by
      rw [flatφ_eq_pcFlat]; exact gh_pcSharp_pcFlat _ _
  have h : pcnEo φ (flatφ φ V) (TauCeti.RoughForm.ofFunction 𝓘₇ u) =
      (fun x => atPoint (k := 3) (TauCeti.RoughForm.interior
        (fun y => pcSharp (atPoint (k := 3) φ y) (atPoint (k := 1) (flatφ φ V) y))
        (fun y => (Theta (φ y) : Alt 4))) x + u x • atPoint φ x) := rfl
  rw [h, e]

theorem gh_muGen_eq (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (V : (x : M) → TangentSpace 𝓘₇ x) (u : M → ℝ) :
    muGen φ V u = TauCeti.mextDeriv (pcnEo φ (flatφ φ V) (TauCeti.RoughForm.ofFunction 𝓘₇ u)) := by
  rw [gh_F_eq]; rfl

theorem gh_F_smooth (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (hφ : TauCeti.IsSmoothForm 𝓘₇ ∞ φ)
    (hp : ∀ x, IsPositive (atPoint (k := 3) φ x)) (V : (x : M) → TangentSpace 𝓘₇ x) (u : M → ℝ)
    (hV : TauCeti.IsSmoothForm 𝓘₇ 1 (flatφ φ V)) (hu : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) 1 u) :
    TauCeti.IsSmoothForm 𝓘₇ 1
      (fun x => atPoint (k := 3) (TauCeti.RoughForm.interior V (fun y => (Theta (φ y) : Alt 4))) x +
        u x • atPoint φ x) := by
  rw [← gh_F_eq]
  exact pcn_isSmoothForm_E φ (flatφ φ V) (TauCeti.RoughForm.ofFunction 𝓘₇ u) hφ hV
    (TauCeti.isSmoothForm_ofFunction_iff.mpr hu) hp

theorem gh_muGen_add (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (hφ : TauCeti.IsSmoothForm 𝓘₇ ∞ φ)
    (hp : ∀ x, IsPositive (atPoint (k := 3) φ x)) (V W : (x : M) → TangentSpace 𝓘₇ x) (u u' : M → ℝ)
    (hV : TauCeti.IsSmoothForm 𝓘₇ 1 (flatφ φ V)) (hu : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) 1 u)
    (hW : TauCeti.IsSmoothForm 𝓘₇ 1 (flatφ φ W)) (hu' : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) 1 u') :
    muGen φ (V + W) (u + u') = muGen φ V u + muGen φ W u' := by
  have hFV := gh_F_smooth φ hφ hp V u hV hu
  have hFW := gh_F_smooth φ hφ hp W u' hW hu'
  have e1 : TauCeti.RoughForm.interior (V + W) (fun y => (Theta (φ y) : Alt 4)) =
      TauCeti.RoughForm.interior V (fun y => (Theta (φ y) : Alt 4)) +
      TauCeti.RoughForm.interior W (fun y => (Theta (φ y) : Alt 4)) :=
    TauCeti.RoughForm.interior_add_field _ _ _
  have hsum : (fun x => atPoint (k := 3) (TauCeti.RoughForm.interior (V + W)
        (fun y => (Theta (φ y) : Alt 4))) x + (u + u') x • atPoint φ x) =
      (fun x => atPoint (k := 3) (TauCeti.RoughForm.interior V (fun y => (Theta (φ y) : Alt 4))) x +
        u x • atPoint φ x) +
      (fun x => atPoint (k := 3) (TauCeti.RoughForm.interior W (fun y => (Theta (φ y) : Alt 4))) x +
        u' x • atPoint φ x) := by
    funext x
    have := congrFun e1 x
    change (TauCeti.RoughForm.interior (V + W) (fun y => (Theta (φ y) : Alt 4))) x +
      (u x + u' x) • φ x = ((TauCeti.RoughForm.interior V (fun y => (Theta (φ y) : Alt 4))) x +
        u x • φ x) + ((TauCeti.RoughForm.interior W (fun y => (Theta (φ y) : Alt 4))) x + u' x • φ x)
    rw [this, add_smul]
    exact add_add_add_comm _ _ _ _
  unfold muGen
  rw [hsum]
  funext x
  have hd1 := (hFV.contDiffWithinAt_inChartAt_self x).differentiableWithinAt (by simp)
  have hd2 := (hFW.contDiffWithinAt_inChartAt_self x).differentiableWithinAt (by simp)
  exact TauCeti.mextDeriv_add hd1 hd2

theorem gh_muGen_smul (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (V : (x : M) → TangentSpace 𝓘₇ x)
    (u : M → ℝ) (W : ℝ) :
    muGen φ (fun x => W • V x) (fun x => W * u x) = W • muGen φ V u := by
  have e : ∀ (X : (x : M) → TangentSpace 𝓘₇ x) (t : M → ℝ), muGen φ X t = TauCeti.mextDeriv
      (TauCeti.RoughForm.interior X (fun y => (Theta (φ y) : Alt 4)) + fun y => t y • φ y) := fun _ _ => rfl
  rw [e, e]
  have h1 : TauCeti.RoughForm.interior (fun x => W • V x) (fun y => (Theta (φ y) : Alt 4)) =
      W • TauCeti.RoughForm.interior V (fun y => (Theta (φ y) : Alt 4)) :=
    TauCeti.RoughForm.interior_smul_field (fun _ => W) V _
  rw [h1, ← TauCeti.mextDeriv_smul]
  congr 1
  funext y
  simp only [Pi.add_apply, Pi.smul_apply, smul_add, smul_smul]

set_option maxRecDepth 100000 in
theorem gh_diracForm_add (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (V V' W : (x : M) → TangentSpace 𝓘₇ x)
    (u u' w : M → ℝ) (hmu : muGen φ V' u' = muGen φ V u + muGen φ W w) :
    diracForm φ V' u' = diracForm φ V u + diracForm φ W w := by
  funext x
  have h1 : ∀ (X : (x : M) → TangentSpace 𝓘₇ x) (t : M → ℝ),
      atPoint (k := 1) (diracForm φ X t) x =
      basisForm fun Z => topRatio (φ x) (ContinuousAlternatingMap.wedge ((Theta (φ x)).curryLeft Z)
        (atPoint (k := 4) (muGen φ X t) x)) := fun _ _ => rfl
  show atPoint (k := 1) (diracForm φ V' u') x =
    atPoint (k := 1) (diracForm φ V u) x + atPoint (k := 1) (diracForm φ W w) x
  rw [h1, h1, h1, hmu]
  have h3 : atPoint (k := 4) (muGen φ V u + muGen φ W w) x =
      atPoint (k := 4) (muGen φ V u) x + atPoint (k := 4) (muGen φ W w) x := rfl
  rw [h3]
  have h4 : ∀ Z : E7, topRatio (φ x) (ContinuousAlternatingMap.wedge ((Theta (φ x)).curryLeft Z)
      (atPoint (k := 4) (muGen φ V u) x + atPoint (k := 4) (muGen φ W w) x)) =
      topRatio (φ x) (ContinuousAlternatingMap.wedge ((Theta (φ x)).curryLeft Z)
        (atPoint (k := 4) (muGen φ V u) x)) +
      topRatio (φ x) (ContinuousAlternatingMap.wedge ((Theta (φ x)).curryLeft Z)
        (atPoint (k := 4) (muGen φ W w) x)) := fun Z => by
    rw [ContinuousAlternatingMap.wedge_add_right]
    exact gh_topRatio_add _ _ _
  simp only [h4]
  exact gh_basisForm_add _ _

set_option maxRecDepth 100000 in
theorem gh_diracForm_smul (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (V : (x : M) → TangentSpace 𝓘₇ x)
    (u : M → ℝ) (W : ℝ) :
    diracForm φ (fun x => W • V x) (fun x => W * u x) = W • diracForm φ V u := by
  funext x
  have h1 : ∀ (X : (x : M) → TangentSpace 𝓘₇ x) (t : M → ℝ),
      atPoint (k := 1) (diracForm φ X t) x =
      basisForm fun Z => topRatio (φ x) (ContinuousAlternatingMap.wedge ((Theta (φ x)).curryLeft Z)
        (atPoint (k := 4) (muGen φ X t) x)) := fun _ _ => rfl
  show atPoint (k := 1) (diracForm φ (fun x => W • V x) (fun x => W * u x)) x =
    W • atPoint (k := 1) (diracForm φ V u) x
  rw [h1, h1, gh_muGen_smul]
  have h3 : atPoint (k := 4) (W • muGen φ V u) x = W • atPoint (k := 4) (muGen φ V u) x := rfl
  rw [h3]
  have h4 : ∀ Z : E7, topRatio (φ x) (ContinuousAlternatingMap.wedge ((Theta (φ x)).curryLeft Z)
      (W • atPoint (k := 4) (muGen φ V u) x)) =
      W * topRatio (φ x) (ContinuousAlternatingMap.wedge ((Theta (φ x)).curryLeft Z)
        (atPoint (k := 4) (muGen φ V u) x)) := fun Z => by
    rw [ContinuousAlternatingMap.wedge_smul_right]
    exact gh_topRatio_smul _ _ _
  simp only [h4]
  exact gh_basisForm_smul _ _

theorem gh_dTheta_smooth (φ η : TauCeti.RoughForm 𝓘₇ M ℝ 3) (hφ : TauCeti.IsSmoothForm 𝓘₇ ∞ φ)
    (hη : TauCeti.IsSmoothForm 𝓘₇ 1 η) (hp : ∀ x, IsPositive (atPoint (k := 3) φ x)) :
    TauCeti.IsSmoothForm 𝓘₇ 1 (ofPt fun x => (fderiv ℝ Theta (atPoint (k := 3) φ x)
      (atPoint (k := 3) η x) : Alt 4)) := by
  have hUo : IsOpen {p : Alt 3 × Alt 3 | IsPositive p.1} :=
    isOpen_setOf_isPositive.preimage continuous_fst
  refine pcn_isSmoothForm_comp (fun w v => (fderiv ℝ Theta w v : Alt 4)) _ hUo ?_
    (fun p hp B => isPositive_pullAlt hp B)
    ?_ φ η hφ hη (fun x => hp x)
  · have hΘ : ContDiffOn ℝ ∞ Theta {w : Alt 3 | IsPositive w} := contDiffOn_Theta
    have hd := hΘ.fderiv_of_isOpen isOpen_setOf_isPositive (m := ∞) (by simp)
    exact (hd.comp (contDiff_fst.contDiffOn (s := {p : Alt 3 × Alt 3 | IsPositive p.1}))
      (fun ⦃p : Alt 3 × Alt 3⦄ (hp : IsPositive p.1) => hp)).clm_apply contDiff_snd.contDiffOn
  · intro p hp B
    exact fderiv_Theta_pullAlt hp B p.2

end GH
end Existence
end EinsteinSmallDiameter
