import EinsteinSmallDiameter.Approx.BulkTorsionAlg2

/-!
# Leibniz rule for products of three 1-forms and differentiability bookkeeping

`bt_leib3`: at a point, `d(a∧(b∧c)) = D3s (da) (db) (dc) a b c` (`D3s` of `BulkTorsionAlg2`) for smooth 1-forms;
`bt_dif_*`: differentiability of the chart expressions of sums and function multiples (for `mextDeriv_add`).
-/

open scoped ContDiff Manifold
open Filter

namespace EinsteinSmallDiameter
namespace Approx
namespace BulkTorsion

open Construction Existence Nil Curv

section Leib
variable {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘(ℝ, E7) ∞ M]

theorem bt_mdiff_of_smooth {k : ℕ} {φ : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ k}
    (h : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ φ) (x : M) :
    MDifferentiableAt 𝓘(ℝ, E7) (𝓘(ℝ, E7).prod 𝓘(ℝ, E7 [⋀^Fin k]→L[ℝ] ℝ))
      (fun y ↦ Bundle.TotalSpace.mk' (E7 [⋀^Fin k]→L[ℝ] ℝ) y (φ y)) x :=
  (((TauCeti.isSmoothForm_def ∞ φ).mp h) x).mdifferentiableAt (by simp)

theorem bt_wedge_ev {k l : ℕ} (φ : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ k) (ψ : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ l) (x : M) :
    atPoint (TauCeti.RoughForm.wedge φ ψ) x = ContinuousAlternatingMap.wedge (atPoint φ x) (atPoint ψ x) := by
  rw [TauCeti.RoughForm.wedge_def, atPoint, TauCeti.RoughForm.wedgeWith_apply']
  rfl

theorem bt_leib2 (b c : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ 1) (hb : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ b)
    (hc : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ c) (x : M) :
    (atPoint (TauCeti.mextDeriv (TauCeti.RoughForm.wedge b c)) x : Alt 3) =
      (ContinuousAlternatingMap.wedge (k := 2) (l := 1) (atPoint (TauCeti.mextDeriv b) x : Alt 2) (atPoint c x) : Alt 3) -
      (ContinuousAlternatingMap.wedge (k := 1) (l := 2) (atPoint b x) (atPoint (TauCeti.mextDeriv c) x : Alt 2) : Alt 3) := by
  ext v
  have h := TauCeti.mextDeriv_wedge (bt_mdiff_of_smooth hb x) (bt_mdiff_of_smooth hc x) v
  have e1 := congrArg (fun A => A (v ∘ Fin.cast (show 1 + 1 + 1 = 1 + 1 + 1 by omega)))
    (bt_wedge_ev (TauCeti.mextDeriv b) c x)
  have e2 := congrArg (fun A => A (v ∘ Fin.cast (show 1 + (1 + 1) = 1 + 1 + 1 by omega)))
    (bt_wedge_ev b (TauCeti.mextDeriv c) x)
  show TauCeti.mextDeriv (TauCeti.RoughForm.wedge b c) x v = _
  rw [h]
  have e1' : ((TauCeti.mextDeriv b).wedge c x) (v ∘ Fin.cast (show 1 + 1 + 1 = 1 + 1 + 1 by omega)) =
      (ContinuousAlternatingMap.wedge (k := 2) (l := 1) (atPoint (TauCeti.mextDeriv b) x : Alt 2) (atPoint c x) : Alt 3) v := e1
  have e2' : (b.wedge (TauCeti.mextDeriv c) x) (v ∘ Fin.cast (show 1 + (1 + 1) = 1 + 1 + 1 by omega)) =
      (ContinuousAlternatingMap.wedge (k := 1) (l := 2) (atPoint b x) (atPoint (TauCeti.mextDeriv c) x : Alt 2) : Alt 3) v := e2
  rw [e1', e2']
  simp only [ContinuousAlternatingMap.sub_apply, pow_one, smul_eq_mul]
  ring


theorem bt_leib12 (a : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ 1) (ψ : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ 2)
    (ha : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ a) (hψ : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ ψ) (x : M) :
    (atPoint (TauCeti.mextDeriv (TauCeti.RoughForm.wedge a ψ)) x : Alt (1 + 2 + 1)) =
      (ContinuousAlternatingMap.wedge (k := 1 + 1) (l := 2) (atPoint (TauCeti.mextDeriv a) x : Alt (1 + 1))
        (atPoint ψ x) : Alt (1 + 1 + 2)) -
      (ContinuousAlternatingMap.wedge (k := 1) (l := 2 + 1) (atPoint a x)
        (atPoint (TauCeti.mextDeriv ψ) x : Alt (2 + 1)) : Alt (1 + (2 + 1))) := by
  ext v
  have h := TauCeti.mextDeriv_wedge (bt_mdiff_of_smooth ha x) (bt_mdiff_of_smooth hψ x) v
  have e1' : ((TauCeti.mextDeriv a).wedge ψ x) (v ∘ Fin.cast (show 1 + 1 + 2 = 1 + 2 + 1 by omega)) =
      (ContinuousAlternatingMap.wedge (k := 1 + 1) (l := 2) (atPoint (TauCeti.mextDeriv a) x : Alt (1 + 1))
        (atPoint ψ x) : Alt (1 + 1 + 2)) (v ∘ Fin.cast (show 1 + 1 + 2 = 1 + 2 + 1 by omega)) :=
    congrArg (fun A => A (v ∘ Fin.cast (show 1 + 1 + 2 = 1 + 2 + 1 by omega)))
      (bt_wedge_ev (TauCeti.mextDeriv a) ψ x)
  have e2' : (a.wedge (TauCeti.mextDeriv ψ) x) (v ∘ Fin.cast (show 1 + (2 + 1) = 1 + 2 + 1 by omega)) =
      (ContinuousAlternatingMap.wedge (k := 1) (l := 2 + 1) (atPoint a x)
        (atPoint (TauCeti.mextDeriv ψ) x : Alt (2 + 1)) : Alt (1 + (2 + 1))) (v ∘ Fin.cast (show 1 + (2 + 1) = 1 + 2 + 1 by omega)) :=
    congrArg (fun A => A (v ∘ Fin.cast (show 1 + (2 + 1) = 1 + 2 + 1 by omega)))
      (bt_wedge_ev a (TauCeti.mextDeriv ψ) x)
  show TauCeti.mextDeriv (TauCeti.RoughForm.wedge a ψ) x v = _
  have hv1 : ∀ W : Alt (1 + 1 + 2), W (v ∘ Fin.cast (show 1 + 1 + 2 = 1 + 2 + 1 by omega)) = W v :=
    fun W => rfl
  have hv2 : ∀ W : Alt (1 + (2 + 1)), W (v ∘ Fin.cast (show 1 + (2 + 1) = 1 + 2 + 1 by omega)) = W v :=
    fun W => rfl
  rw [h, e1', e2', hv1, hv2]
  simp only [ContinuousAlternatingMap.sub_apply, pow_one, smul_eq_mul]
  ring

set_option maxRecDepth 8000 in
theorem bt_leib3 (a b c : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ 1) (ha : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ a)
    (hb : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ b) (hc : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ c) (x : M) :
    (atPoint (TauCeti.mextDeriv (TauCeti.RoughForm.wedge a (TauCeti.RoughForm.wedge b c))) x : Alt 4) =
      D3s (atPoint (TauCeti.mextDeriv a) x : Alt 2) (atPoint (TauCeti.mextDeriv b) x : Alt 2)
        (atPoint (TauCeti.mextDeriv c) x : Alt 2) (atPoint a x) (atPoint b x) (atPoint c x) := by
  have hbc : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (TauCeti.RoughForm.wedge b c) := hb.wedge hc
  rw [bt_leib12 a _ ha hbc x, bt_leib2 b c hb hc x, bt_wedge_ev b c x]
  rfl

/-- the chart expression of a function multiple of a form is differentiable -/
theorem bt_dif_fsmul {k : ℕ} (f : M → ℝ) (φ : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ k) (x : M)
    (hf : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, ℝ) f x)
    (hφ : DifferentiableWithinAt ℝ (TauCeti.RoughForm.inChartAt φ x)
      (Set.range (𝓘(ℝ, E7) : ModelWithCorners ℝ E7 E7)) (extChartAt 𝓘(ℝ, E7) x x)) :
    DifferentiableWithinAt ℝ
      (TauCeti.RoughForm.inChartAt (I := 𝓘(ℝ, E7)) (fun y => f y • φ y : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ k) x)
      (Set.range (𝓘(ℝ, E7) : ModelWithCorners ℝ E7 E7)) (extChartAt 𝓘(ℝ, E7) x x) := by
  have hf' : DifferentiableWithinAt ℝ (fun z => f ((extChartAt 𝓘(ℝ, E7) x).symm z))
      (Set.range (𝓘(ℝ, E7) : ModelWithCorners ℝ E7 E7)) (extChartAt 𝓘(ℝ, E7) x x) := by
    have := hf.differentiableWithinAt_writtenInExtChartAt
    simpa [writtenInExtChartAt, Function.comp_def] using this
  have hfun : TauCeti.RoughForm.inChartAt (I := 𝓘(ℝ, E7)) (fun y => f y • φ y : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ k) x =
      fun z => f ((extChartAt 𝓘(ℝ, E7) x).symm z) • TauCeti.RoughForm.inChartAt φ x z :=
    funext fun z => TauCeti.RoughForm.inChartAt_fun_smul f φ x z
  rw [hfun]
  exact hf'.smul hφ

/-- Leibniz rule for a function multiple of a smooth 3-form, at a point: `d(fφ) = df∧φ + f dφ`. -/
theorem bt_leibF (f : M → ℝ) (φ : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ 3) (x : M)
    (hf : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, ℝ) f x) (hφ : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ φ) :
    (atPoint (TauCeti.mextDeriv (fun y => f y • φ y : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ 3)) x : Alt (3 + 1)) =
      (ContinuousAlternatingMap.wedge (k := 0 + 1) (l := 3)
        (atPoint (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, E7) f)) x : Alt (0 + 1))
        (atPoint φ x) : Alt (0 + 1 + 3)) + f x • (atPoint (TauCeti.mextDeriv φ) x : Alt (3 + 1)) := by
  ext v
  have h := TauCeti.mextDeriv_fun_smul (I := 𝓘(ℝ, E7)) hf (bt_mdiff_of_smooth hφ x) v
  have e1' : ((TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, E7) f)).wedge φ x)
      (v ∘ Fin.cast (show 0 + 1 + 3 = 3 + 1 by omega)) =
      (ContinuousAlternatingMap.wedge (k := 0 + 1) (l := 3)
        (atPoint (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, E7) f)) x : Alt (0 + 1))
        (atPoint φ x) : Alt (0 + 1 + 3)) (v ∘ Fin.cast (show 0 + 1 + 3 = 3 + 1 by omega)) :=
    congrArg (fun A => A (v ∘ Fin.cast (show 0 + 1 + 3 = 3 + 1 by omega)))
      (bt_wedge_ev (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, E7) f)) φ x)
  have hv1 : ∀ W : Alt (0 + 1 + 3), W (v ∘ Fin.cast (show 0 + 1 + 3 = 3 + 1 by omega)) = W v :=
    fun W => rfl
  show TauCeti.mextDeriv (fun y => f y • φ y : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ 3) x v = _
  rw [h, e1', hv1]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rfl

end Leib
end BulkTorsion
end Approx
end EinsteinSmallDiameter
