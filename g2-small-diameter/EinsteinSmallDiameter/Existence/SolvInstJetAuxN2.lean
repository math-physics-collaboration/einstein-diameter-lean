import EinsteinSmallDiameter.Existence.SolvInstJetAuxG
import EinsteinSmallDiameter.Existence.PackageFieldsIdentity
import EinsteinSmallDiameter.Existence.CoreVectorVAux2
import EinsteinSmallDiameter.Existence.SolvInstOpsAux3
import EinsteinSmallDiameter.Existence.SolvInstOpsAux5
import EinsteinSmallDiameter.Existence.SolvInstJetAuxN2a

/-!
# Helpers for `SolvInstJetAuxN`: degree-cast-free proofs of `wedge_curry_zero` and `noether_leibniz`

The obstacle (two wedge summands of defeq but not syntactically equal degrees
`3 + (3 + 1)` and `3 + 1 + 3` inside `DFunLike.coe` instance arguments) is avoided as follows (all four
points were needed; the elaborator/kernel dies if any is skipped):
* every identity is stated and proved EVALUATED on a tuple `v : Fin 7 → E7` (real numbers), never as an
  equality of alternating maps of different degrees;
* equalities between wedges that only differ by the spelling of a degree (`(k := 2 + 1)` vs `(k := 3)`)
  are proved at the level of FORMS by `rfl` (works), and then applied to `v` by
  `congrArg (fun F : Alt (3 + 4) => F v)`; an applied `rfl`, `rw` of `v ∘ Fin.cast _ = v` followed by
  `rfl`-closing, or `exact` of an applied statement with different hidden degrees dies;
* the Leibniz rule is first proved for ABSTRACT atoms (`nj_leib_gen`: forms `A B C F X` with equations
  `A = atPoint ..`), so that the kernel only ever compares terms in which the hidden degrees are variables;
* the last conversion (`nj_leib24`) needs `maxRecDepth 100000` / `maxHeartbeats 800000` (elaborator only).
-/

open scoped Manifold ContDiff
namespace EinsteinSmallDiameter
namespace Existence
local notation "𝓘₇" => 𝓘(ℝ, E7)
namespace SolvJetAux
open G2 E7

variable {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘₇ ∞ M]

theorem nj_wedge_rough_pt {k l : ℕ} (φ : TauCeti.RoughForm 𝓘₇ M ℝ k)
    (ψ : TauCeti.RoughForm 𝓘₇ M ℝ l) (q : M) (v : Fin (k + l) → E7) :
    (TauCeti.RoughForm.wedge φ ψ q) v =
      (ContinuousAlternatingMap.wedge (atPoint φ q) (atPoint ψ q)) v := by
  rw [TauCeti.RoughForm.wedge_def, TauCeti.RoughForm.wedgeWith_apply']
  rfl


theorem nj_leib_pt {k l : ℕ} (α : TauCeti.RoughForm 𝓘₇ M ℝ k) (f : TauCeti.RoughForm 𝓘₇ M ℝ l)
    (hα : TauCeti.IsSmoothForm 𝓘₇ ∞ α) (hf : TauCeti.IsSmoothForm 𝓘₇ ∞ f) (x : M)
    (v : Fin (k + l + 1) → E7) :
    atPoint (k := k + l + 1) (TauCeti.mextDeriv (TauCeti.RoughForm.wedge α f :
        TauCeti.RoughForm 𝓘₇ M ℝ (k + l))) x v =
      ContinuousAlternatingMap.wedge (k := k + 1) (l := l) (atPoint (k := k + 1) (TauCeti.mextDeriv α) x)
        (atPoint f x) (v ∘ Fin.cast (show k + 1 + l = k + l + 1 by omega)) +
      (-1 : ℝ) ^ k • ContinuousAlternatingMap.wedge (k := k) (l := l + 1) (atPoint α x)
        (atPoint (k := l + 1) (TauCeti.mextDeriv f) x) (v ∘ Fin.cast (show k + (l + 1) = k + l + 1 by omega)) := by
  have := TauCeti.SmoothForm.mextDeriv_wedge_apply (I := 𝓘₇)
    (⟨α, TauCeti.IsSmoothForm.mem_smoothBundleForms hα⟩ : TauCeti.SmoothForm 𝓘₇ M ℝ k)
    (⟨f, TauCeti.IsSmoothForm.mem_smoothBundleForms hf⟩ : TauCeti.SmoothForm 𝓘₇ M ℝ l) x v
  simp only at this
  refine this.trans ?_
  exact congrArg₂ (· + ·) (nj_wedge_rough_pt _ _ x _) (congrArg _ (nj_wedge_rough_pt _ _ x _))



theorem nj_cast34 (A : Alt 3) (b : Alt 4) (v : Fin 7 → E7) (h : 2 + 1 + 4 = 2 + 4 + 1) :
    ContinuousAlternatingMap.wedge (k := 2 + 1) (l := 4) A b (v ∘ Fin.cast h) =
      (ContinuousAlternatingMap.wedge (k := 3) (l := 4) A b : Alt 7) v := by
  have hc : (v ∘ Fin.cast h : Fin (2 + 1 + 4) → E7) = v := rfl
  refine (congrArg (fun u : Fin (2 + 1 + 4) → E7 =>
    ContinuousAlternatingMap.wedge (k := 2 + 1) (l := 4) A b u) hc).trans ?_
  exact congrArg (fun F : Alt (3 + 4) => F v)
    (rfl : (ContinuousAlternatingMap.wedge (k := 2 + 1) (l := 4) A b : Alt (3 + 4)) =
      ContinuousAlternatingMap.wedge (k := 3) (l := 4) A b)


theorem nj_cast25 (A : Alt 2) (b : Alt 5) (v : Fin 7 → E7) (h : 2 + (4 + 1) = 2 + 4 + 1) :
    ContinuousAlternatingMap.wedge (k := 2) (l := 4 + 1) A b (v ∘ Fin.cast h) =
      (ContinuousAlternatingMap.wedge (k := 2) (l := 5) A b : Alt 7) v := by
  have hc : (v ∘ Fin.cast h : Fin (2 + (4 + 1)) → E7) = v := rfl
  refine (congrArg (fun u : Fin (2 + (4 + 1)) → E7 =>
    ContinuousAlternatingMap.wedge (k := 2) (l := 4 + 1) A b u) hc).trans ?_
  exact congrArg (fun F : Alt (2 + 5) => F v)
    (rfl : (ContinuousAlternatingMap.wedge (k := 2) (l := 4 + 1) A b : Alt (2 + 5)) =
      ContinuousAlternatingMap.wedge (k := 2) (l := 5) A b)



theorem nj_add_left_ap {k l : ℕ} (A B : Alt k) (b : Alt l) (v : Fin (k + l) → E7) :
    ContinuousAlternatingMap.wedge (A + B) b v =
      ContinuousAlternatingMap.wedge A b v + ContinuousAlternatingMap.wedge B b v := by
  rw [ContinuousAlternatingMap.wedge_add_left]; rfl




theorem nj_alg (g P Q : Alt 3) (a : Alt 2) (b : Alt 4) (db : Alt 5) (hg : g = P + Q) (X : Alt 7)
    (hX : ∀ v : Fin 7 → E7, X v = (ContinuousAlternatingMap.wedge (k := 3) (l := 4) P b : Alt 7) v +
      (-1 : ℝ) ^ 2 • (ContinuousAlternatingMap.wedge (k := 2) (l := 5) a db : Alt 7) v) :
    (@id (Alt 7) (-(ContinuousAlternatingMap.wedge (k := 2) (l := 5) a db : Alt 7) +
      (ContinuousAlternatingMap.wedge (k := 3) (l := 4) Q b : Alt 7))) =
      (@id (Alt 7) (ContinuousAlternatingMap.wedge (k := 3) (l := 4) g b : Alt 7)) - X := by
  subst hg
  refine ContinuousAlternatingMap.ext fun (v : Fin 7 → E7) => ?_
  have h1 := nj_add_left_ap (k := 3) (l := 4) P Q b v
  have h2 := hX v
  simp only [id, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.neg_apply]
  rw [h1, h2]
  norm_num
  ring






theorem nj_leib_gen {k l : ℕ} (α : TauCeti.RoughForm 𝓘₇ M ℝ k) (f : TauCeti.RoughForm 𝓘₇ M ℝ l)
    (hα : TauCeti.IsSmoothForm 𝓘₇ ∞ α) (hf : TauCeti.IsSmoothForm 𝓘₇ ∞ f) (x : M)
    (A : Alt (k + 1)) (F : Alt l) (B : Alt k) (C : Alt (l + 1)) (X : Alt (k + l + 1))
    (hA : A = atPoint (k := k + 1) (TauCeti.mextDeriv α) x) (hB : B = atPoint (k := k) α x)
    (hC : C = atPoint (k := l + 1) (TauCeti.mextDeriv f) x) (hF : F = atPoint (k := l) f x)
    (hX : X = atPoint (k := k + l + 1) (TauCeti.mextDeriv (TauCeti.RoughForm.wedge α f)) x)
    (v : Fin (k + l + 1) → E7) :
    X v = ContinuousAlternatingMap.wedge (k := k + 1) (l := l) A F
        (v ∘ Fin.cast (show k + 1 + l = k + l + 1 by omega)) +
      (-1 : ℝ) ^ k • ContinuousAlternatingMap.wedge (k := k) (l := l + 1) B C
        (v ∘ Fin.cast (show k + (l + 1) = k + l + 1 by omega)) := by
  subst hA hB hC hF hX
  exact nj_leib_pt α f hα hf x v


theorem nj_u5 (X : Alt (2 + 4 + 1)) (A : Alt 3) (F : Alt 4) (B : Alt 2) (C : Alt 5) (v : Fin 7 → E7)
    (h : X v = ContinuousAlternatingMap.wedge (k := 2 + 1) (l := 4) A F
        (v ∘ Fin.cast (show 2 + 1 + 4 = 2 + 4 + 1 by omega)) +
      (-1 : ℝ) ^ 2 • ContinuousAlternatingMap.wedge (k := 2) (l := 4 + 1) B C
        (v ∘ Fin.cast (show 2 + (4 + 1) = 2 + 4 + 1 by omega))) :
    (X : Alt 7) v = (ContinuousAlternatingMap.wedge (k := 3) (l := 4) A F : Alt 7) v +
      (-1 : ℝ) ^ 2 • (ContinuousAlternatingMap.wedge (k := 2) (l := 5) B C : Alt 7) v := by
  rw [h, nj_cast34, nj_cast25]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem nj_leib24 (α : TauCeti.RoughForm 𝓘₇ M ℝ 2) (f : TauCeti.RoughForm 𝓘₇ M ℝ 4)
    (hα : TauCeti.IsSmoothForm 𝓘₇ ∞ α) (hf : TauCeti.IsSmoothForm 𝓘₇ ∞ f) (x : M)
    (A : Alt 3) (F : Alt 4) (B : Alt 2) (C : Alt 5) (X : Alt 7)
    (hA : A = atPoint (k := 2 + 1) (TauCeti.mextDeriv α) x) (hB : B = atPoint (k := 2) α x)
    (hC : C = atPoint (k := 4 + 1) (TauCeti.mextDeriv f) x) (hF : F = atPoint (k := 4) f x)
    (hX : X = atPoint (k := 2 + 4 + 1) (TauCeti.mextDeriv (TauCeti.RoughForm.wedge α f)) x)
    (v : Fin 7 → E7) :
    X v = (ContinuousAlternatingMap.wedge (k := 3) (l := 4) A F : Alt 7) v +
      (-1 : ℝ) ^ 2 • (ContinuousAlternatingMap.wedge (k := 2) (l := 5) B C : Alt 7) v := by
  have h := nj_leib_gen (k := 2) (l := 4) α f hα hf x A F B C X hA hB hC hF hX v
  exact nj_u5 X A F B C v h


set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem nj_main (D : G2Datum) (f : TauCeti.RoughForm 𝓘₇ D.M ℝ 4)
    (hf : TauCeti.IsSmoothForm 𝓘₇ ∞ f) (Z : (x : D.M) → TangentSpace 𝓘₇ x) (x : D.M)
    (α : TauCeti.RoughForm 𝓘₇ D.M ℝ 2) (hint : TauCeti.IsSmoothForm 𝓘₇ ∞ α)
    (hα : atPoint (k := 2) α x = (atPoint (k := 3) D.φ x).curryLeft (Z x))
    (hg : atPoint (k := 3) (D.gaugeMap Z) x =
      atPoint (k := 3) (TauCeti.mextDeriv α) x +
        (atPoint (k := 4) (TauCeti.mextDeriv D.φ) x).curryLeft (Z x)) :
    (@id (Alt 7) (-(ContinuousAlternatingMap.wedge ((atPoint (k := 3) D.φ x).curryLeft (Z x))
          (atPoint (k := 5) (TauCeti.mextDeriv f) x) : Alt 7) +
        (ContinuousAlternatingMap.wedge ((atPoint (k := 4) (TauCeti.mextDeriv D.φ) x).curryLeft (Z x))
          (atPoint (k := 4) f x) : Alt 7))) =
      (@id (Alt 7) (ContinuousAlternatingMap.wedge (atPoint (k := 3) (D.gaugeMap Z) x) (atPoint (k := 4) f x) : Alt 7)) -
      atPoint (k := 7) (TauCeti.mextDeriv (TauCeti.RoughForm.wedge α f)) x := by
  have hX : ∀ v : Fin 7 → E7, (atPoint (k := 7) (TauCeti.mextDeriv (TauCeti.RoughForm.wedge α f)) x) v =
      (ContinuousAlternatingMap.wedge (k := 3) (l := 4) (atPoint (k := 3) (TauCeti.mextDeriv α) x)
        (atPoint (k := 4) f x) : Alt 7) v +
      (-1 : ℝ) ^ 2 • (ContinuousAlternatingMap.wedge (k := 2) (l := 5)
        ((atPoint (k := 3) D.φ x).curryLeft (Z x)) (atPoint (k := 5) (TauCeti.mextDeriv f) x) : Alt 7) v :=
    fun v => nj_leib24 α f hint hf x _ _ _ _ _ rfl hα.symm rfl rfl rfl v
  exact nj_alg _ _ _ _ _ _ hg _ hX

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem nj_leibniz_alt (D : G2Datum) (f : TauCeti.RoughForm 𝓘₇ D.M ℝ 4)
    (hf : TauCeti.IsSmoothForm 𝓘₇ ∞ f) (Z : (x : D.M) → TangentSpace 𝓘₇ x)
    (hZ : SmoothVF D.toSevenManifold Z) (x : D.M) :
    (@id (Alt 7) (-(ContinuousAlternatingMap.wedge ((atPoint (k := 3) D.φ x).curryLeft (Z x))
          (atPoint (k := 5) (TauCeti.mextDeriv f) x) : Alt 7) +
        (ContinuousAlternatingMap.wedge ((atPoint (k := 4) (TauCeti.mextDeriv D.φ) x).curryLeft (Z x))
          (atPoint (k := 4) f x) : Alt 7))) =
      (@id (Alt 7) (ContinuousAlternatingMap.wedge (atPoint (k := 3) (D.gaugeMap Z) x) (atPoint (k := 4) f x) : Alt 7)) -
      atPoint (k := 7) (TauCeti.mextDeriv
        (TauCeti.RoughForm.wedge (TauCeti.RoughForm.interior Z D.φ) f)) x := by
  have hint : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.RoughForm.interior Z D.φ) := D.smooth.interior hZ
  have hα : atPoint (k := 2) (TauCeti.RoughForm.interior Z D.φ) x = (atPoint (k := 3) D.φ x).curryLeft (Z x) :=
    TauCeti.RoughForm.interior_apply_eq_curryLeft Z D.φ x
  have hβ : atPoint (k := 3) (TauCeti.RoughForm.interior Z (TauCeti.mextDeriv D.φ)) x =
      (atPoint (k := 4) (TauCeti.mextDeriv D.φ) x).curryLeft (Z x) :=
    TauCeti.RoughForm.interior_apply_eq_curryLeft Z (TauCeti.mextDeriv D.φ) x
  have hg : atPoint (k := 3) (D.gaugeMap Z) x =
      atPoint (k := 3) (TauCeti.mextDeriv (TauCeti.RoughForm.interior Z D.φ)) x +
        (atPoint (k := 4) (TauCeti.mextDeriv D.φ) x).curryLeft (Z x) :=
    (rfl : atPoint (k := 3) (D.gaugeMap Z) x =
      atPoint (k := 3) (TauCeti.mextDeriv (TauCeti.RoughForm.interior Z D.φ)) x +
        atPoint (k := 3) (TauCeti.RoughForm.interior Z (TauCeti.mextDeriv D.φ)) x).trans
      (congrArg (fun y => atPoint (k := 3) (TauCeti.mextDeriv (TauCeti.RoughForm.interior Z D.φ)) x + y) hβ)
  exact nj_main D f hf Z x _ hint hα hg

end SolvJetAux
end Existence
end EinsteinSmallDiameter
