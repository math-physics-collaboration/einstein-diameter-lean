import EinsteinSmallDiameter.Existence.SolvInstStepsSplitR
import EinsteinSmallDiameter.Existence.SolvInstJetAuxN2
import EinsteinSmallDiameter.Existence.SolvInstJetAuxN3

/-!
# Helpers (1): the formal codifferential `exists_codiff` (Stokes for `w ∧ ⋆χ`)
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set MeasureTheory

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace GrpE

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

theorem cast43 (A : Alt 4) (b : Alt 3) (v : Fin 7 → E7) (h : 3 + 1 + 3 = 3 + 3 + 1) :
    ContinuousAlternatingMap.wedge (k := 3 + 1) (l := 3) A b (v ∘ Fin.cast h) =
      (ContinuousAlternatingMap.wedge (k := 4) (l := 3) A b : Alt 7) v := by
  have hc : (v ∘ Fin.cast h : Fin (3 + 1 + 3) → E7) = v := rfl
  refine (congrArg (fun u : Fin (3 + 1 + 3) → E7 =>
    ContinuousAlternatingMap.wedge (k := 3 + 1) (l := 3) A b u) hc).trans ?_
  exact congrArg (fun F : Alt (4 + 3) => F v)
    (rfl : (ContinuousAlternatingMap.wedge (k := 3 + 1) (l := 3) A b : Alt (4 + 3)) =
      ContinuousAlternatingMap.wedge (k := 4) (l := 3) A b)

theorem cast34' (A : Alt 3) (b : Alt 4) (v : Fin 7 → E7) (h : 3 + (3 + 1) = 3 + 3 + 1) :
    ContinuousAlternatingMap.wedge (k := 3) (l := 3 + 1) A b (v ∘ Fin.cast h) =
      (ContinuousAlternatingMap.wedge (k := 3) (l := 4) A b : Alt 7) v := by
  have hc : (v ∘ Fin.cast h : Fin (3 + (3 + 1)) → E7) = v := rfl
  refine (congrArg (fun u : Fin (3 + (3 + 1)) → E7 =>
    ContinuousAlternatingMap.wedge (k := 3) (l := 3 + 1) A b u) hc).trans ?_
  exact congrArg (fun F : Alt (3 + 4) => F v)
    (rfl : (ContinuousAlternatingMap.wedge (k := 3) (l := 3 + 1) A b : Alt (3 + 4)) =
      ContinuousAlternatingMap.wedge (k := 3) (l := 4) A b)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
/-- Leibniz for `d(w ∧ ν)`, `w, ν` 3-forms, evaluated on a 7-tuple. -/
theorem leib33 {M : Type} [TopologicalSpace M] [ChartedSpace E7 M]
    [IsManifold 𝓘₇ ∞ M] (α f : TauCeti.RoughForm 𝓘₇ M ℝ 3)
    (hα : TauCeti.IsSmoothForm 𝓘₇ ∞ α) (hf : TauCeti.IsSmoothForm 𝓘₇ ∞ f) (x : M)
    (A : Alt 4) (F : Alt 3) (B : Alt 3) (C : Alt 4) (X : Alt 7)
    (hA : A = atPoint (k := 3 + 1) (TauCeti.mextDeriv α) x) (hB : B = atPoint (k := 3) α x)
    (hC : C = atPoint (k := 3 + 1) (TauCeti.mextDeriv f) x) (hF : F = atPoint (k := 3) f x)
    (hX : X = atPoint (k := 3 + 3 + 1) (TauCeti.mextDeriv (TauCeti.RoughForm.wedge α f)) x)
    (v : Fin 7 → E7) :
    X v = (ContinuousAlternatingMap.wedge (k := 4) (l := 3) A F : Alt 7) v +
      (-1 : ℝ) ^ 3 • (ContinuousAlternatingMap.wedge (k := 3) (l := 4) B C : Alt 7) v := by
  have h := SolvJetAux.nj_leib_gen (k := 3) (l := 3) α f hα hf x A F B C X hA hB hC hF hX v
  rw [h, cast43, cast34']

theorem swap43 (A : Alt 4) (F : Alt 3) (v : Fin 7 → E7) :
    (ContinuousAlternatingMap.wedge (k := 4) (l := 3) A F : Alt 7) v =
      (ContinuousAlternatingMap.wedge (k := 3) (l := 4) F A : Alt 7) v := by
  have h := ContinuousAlternatingMap.wedge_comm (k := 4) (l := 3) A F v
  have h2 : (-1 : ℝ) ^ (4 * 3) = 1 := by norm_num
  rw [h2, one_smul] at h
  refine h.trans ?_
  have hc : (v ∘ Fin.cast (Nat.add_comm 3 4) : Fin (3 + 4) → E7) = v := rfl
  exact congrArg (fun u : Fin (3 + 4) → E7 => (ContinuousAlternatingMap.wedge (k := 3) (l := 4) F A) u) hc

theorem alg33 (A : Alt 4) (F : Alt 3) (B : Alt 3) (C : Alt 4) (X : Alt 7)
    (hX : ∀ v : Fin 7 → E7, X v = (ContinuousAlternatingMap.wedge (k := 4) (l := 3) A F : Alt 7) v +
      (-1 : ℝ) ^ 3 • (ContinuousAlternatingMap.wedge (k := 3) (l := 4) B C : Alt 7) v) :
    X = (ContinuousAlternatingMap.wedge (k := 3) (l := 4) F A : Alt 7) -
      (ContinuousAlternatingMap.wedge (k := 3) (l := 4) B C : Alt 7) := by
  refine ContinuousAlternatingMap.ext fun (v : Fin 7 → E7) => ?_
  rw [hX v, swap43]
  simp only [ContinuousAlternatingMap.sub_apply]
  norm_num
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
/-- `topRatio(d(w ∧ ν)) = ⟨ν, ⋆dw⟩ - ⟨w, ⋆dν⟩` pointwise. -/
theorem codiff_pt (D : G2Datum) (w ν : TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (hw : TauCeti.IsSmoothForm 𝓘₇ ∞ w) (hν : TauCeti.IsSmoothForm 𝓘₇ ∞ ν) (x : D.M) :
    topRatio (atPoint (k := 3) D.φ x) (atPoint (k := 7) (TauCeti.mextDeriv
        (TauCeti.RoughForm.wedge w ν)) x) =
      inner3φ (D.φ x) (atPoint (k := 3) ν x)
          (starφ (D.φ x) Models.four_add_three (atPoint (k := 4) (TauCeti.mextDeriv w) x)) -
        inner3φ (D.φ x) (atPoint (k := 3) w x)
          (starφ (D.φ x) Models.four_add_three (atPoint (k := 4) (TauCeti.mextDeriv ν) x)) := by
  have hX := alg33 (atPoint (k := 4) (TauCeti.mextDeriv w) x) (atPoint (k := 3) ν x)
    (atPoint (k := 3) w x) (atPoint (k := 4) (TauCeti.mextDeriv ν) x)
    (atPoint (k := 7) (TauCeti.mextDeriv (TauCeti.RoughForm.wedge w ν)) x)
    (fun v => leib33 w ν hw hν x _ _ _ _ _ rfl rfl rfl rfl rfl v)
  rw [hX, sdo_topRatio_sub]
  rw [SolvJetAux.topRatio_wedge_eq_inner3φ (four_add_three := Models.four_add_three),
    SolvJetAux.topRatio_wedge_eq_inner3φ (four_add_three := Models.four_add_three)]
  rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 800000 in
/-- Every smooth 4-form has a formal codifferential `χ' = ⋆ d ⋆ χ` (Stokes). -/
theorem exists_codiff_aux (D : G2Datum) (χ : TauCeti.RoughForm 𝓘₇ D.M ℝ 4)
    (hχ : TauCeti.IsSmoothForm 𝓘₇ ∞ χ) :
    ∃ χ' : TauCeti.RoughForm 𝓘₇ D.M ℝ 3, TauCeti.IsSmoothForm 𝓘₇ ∞ χ' ∧
      ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 3, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
        ⟪smL D 4 (TauCeti.mextDeriv w), smL D 4 χ⟫ = ⟪smL D 3 w, smL D 3 χ'⟫ := by
  let ν : TauCeti.RoughForm 𝓘₇ D.M ℝ 3 := fun x => starφ (D.φ x) Models.four_add_three (χ x)
  have hν : TauCeti.IsSmoothForm 𝓘₇ ∞ ν :=
    SolvOpsAux.isSmoothForm_starLg D (a := 4) (b := 3) (by norm_num) χ hχ
  have hdν : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mextDeriv ν) := SolvOpsAux.isSmoothForm_mextDeriv' hν
  let χ' : TauCeti.RoughForm 𝓘₇ D.M ℝ 3 := fun x =>
    starφ (D.φ x) Models.four_add_three (atPoint (k := 4) (TauCeti.mextDeriv ν) x)
  have hχ' : TauCeti.IsSmoothForm 𝓘₇ ∞ χ' :=
    SolvOpsAux.isSmoothForm_starLg D (a := 4) (b := 3) (by norm_num) _ hdν
  refine ⟨χ', hχ', fun w hw => ?_⟩
  have hdw : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mextDeriv w) := SolvOpsAux.isSmoothForm_mextDeriv' hw
  rw [inner_smL D _ _ hdw hχ, inner_smL D _ _ hw hχ']
  have h0 := SolvJetAux.integral_topRatio_mextDeriv D (TauCeti.RoughForm.wedge w ν)
    (hw.wedge hν)
  have e : ∀ z : TauCeti.WithMetric (Assembly.formMetric D),
      topRatio (atPoint (k := 3) D.φ z.ofWithMetric) (atPoint (k := 7) (TauCeti.mextDeriv
        (TauCeti.RoughForm.wedge w ν)) z.ofWithMetric) =
      pairK D (TauCeti.mextDeriv w) χ z - pairK D w χ' z := by
    intro z
    rw [codiff_pt D w ν hw hν]
    congr 1
    · refine (grpD_inner3_eq _ _ _).trans ?_
      refine (grpD_innerKφ_star (D.φ z.ofWithMetric) Models.four_add_three (χ z.ofWithMetric)
        (atPoint (k := 4) (TauCeti.mextDeriv w) z.ofWithMetric)).trans ?_
      exact L2FormsAux.innerKφ_comm _ _ _
    · exact grpD_inner3_eq _ _ _
  simp only [e] at h0
  rw [integral_sub (pairK_integrable D _ _ hdw hχ) (pairK_integrable D _ _ hw hχ')] at h0
  exact sub_eq_zero.mp h0

/-- A class of `L²_φ(Λᵏ)` orthogonal to all smooth classes is zero. -/
theorem eq_zero_of_smL_orth {D : G2Datum} {k : ℕ} (u : L2F D k)
    (h : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ k, TauCeti.IsSmoothForm 𝓘₇ ∞ w → ⟪u, smL D k w⟫ = 0) :
    u = 0 := by
  have hcl : IsClosed {x : HF D.toSevenManifold k 0 | ⟪u, toL2 D k x⟫ = 0} :=
    isClosed_eq (continuous_const.inner (toL2 D k).continuous) continuous_const
  have hall : ∀ x : HF D.toSevenManifold k 0, ⟪u, toL2 D k x⟫ = 0 := fun x => by
    refine closure_minimal ?_ hcl (smH_dense D.toSevenManifold k 0 x)
    rintro _ ⟨α, hα, rfl⟩
    exact h α hα
  have := hall ((toL2 D k).symm u)
  simpa using this

end GrpE
end Existence
end EinsteinSmallDiameter
