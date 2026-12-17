import EinsteinSmallDiameter.Existence.ChartSystemSymbol
import EinsteinSmallDiameter.Existence.ChartSystemSymbolAux2
import EinsteinSmallDiameter.Existence.ChartSystemAuxNat2

/-!
# Aux 2 for `ChartSystemFactor.lean`: naturality of the symbol `csymPhi0` under `GL(7)`

`csymPhi0 (A^*w) (A^*∘Z∘A) = A^*(csymPhi0 w Z)` componentwise (`fac_phi0_pull`): alternatization commutes with
pull-back (`alternatizeUncurryFin_compContinuousLinearMap`), `Θ'`, `S`, `T`, `⋆`, `⟨,⟩_w` are natural
(`Theta_pullAlt`, `csn_*_pullAlt`), and the gauge row transforms as a 1-form.
-/

open scoped RealInnerProductSpace ContDiff
namespace EinsteinSmallDiameter
namespace Existence
open E7

theorem fac_alt_pull {n : ℕ} (A : E7 →L[ℝ] E7) (Z : E7 →L[ℝ] Alt n) :
    ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E7 ℝ ((csymCompCLM A).comp (Z.comp A)) =
      pullAlt A (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E7 ℝ Z) := by
  rw [ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply,
    ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]
  exact (ContinuousAlternatingMap.alternatizeUncurryFin_compContinuousLinearMap Z A).symm

theorem fac_isPositive_pull {w : Alt 3} (hw : IsPositive w) (A : E7 ≃L[ℝ] E7) :
    IsPositive (pullAlt (A : E7 →L[ℝ] E7) w) := by
  obtain ⟨B, rfl⟩ := hw
  refine ⟨A.trans B, ?_⟩
  rw [← pullAlt_comp]; rfl

theorem fac_csymTh_pull {w : Alt 3} (hw : IsPositive w) (A : E7 ≃L[ℝ] E7) (x : Alt 3) :
    csymTh (pullAlt (A : E7 →L[ℝ] E7) w) (pullAlt (A : E7 →L[ℝ] E7) x) =
      pullAlt (A : E7 →L[ℝ] E7) (csymTh w x) := by
  have hd : DifferentiableAt ℝ Theta w :=
    (contDiffOn_Theta.contDiffAt (isOpen_setOf_isPositive.mem_nhds hw)).differentiableAt (by simp)
  have hpos' : IsPositive (pullAlt (A : E7 →L[ℝ] E7) w) := fac_isPositive_pull hw A
  have hd' : DifferentiableAt ℝ Theta (pullAlt (A : E7 →L[ℝ] E7) w) :=
    (contDiffOn_Theta.contDiffAt (isOpen_setOf_isPositive.mem_nhds hpos')).differentiableAt (by simp)
  have hev : (fun y : Alt 3 => Theta (pullAlt (A : E7 →L[ℝ] E7) y)) =ᶠ[nhds w]
      (fun y => pullAlt (A : E7 →L[ℝ] E7) (Theta y)) := by
    filter_upwards [isOpen_setOf_isPositive.mem_nhds hw] with y hy
    exact Theta_pullAlt hy A
  have h1 := hev.fderiv_eq (𝕜 := ℝ)
  have hApull : HasFDerivAt (fun y : Alt 3 => pullAlt (A : E7 →L[ℝ] E7) y)
      (csymCompCLM (k := 3) (A : E7 →L[ℝ] E7)) w := (csymCompCLM (k := 3) (A : E7 →L[ℝ] E7)).hasFDerivAt
  have hApull4 : HasFDerivAt (fun y : Alt 4 => pullAlt (A : E7 →L[ℝ] E7) y)
      (csymCompCLM (k := 4) (A : E7 →L[ℝ] E7)) (Theta w) :=
    (csymCompCLM (k := 4) (A : E7 →L[ℝ] E7)).hasFDerivAt
  have hL : fderiv ℝ (fun y : Alt 3 => Theta (pullAlt (A : E7 →L[ℝ] E7) y)) w =
      (fderiv ℝ Theta (pullAlt (A : E7 →L[ℝ] E7) w)).comp (csymCompCLM (k := 3) (A : E7 →L[ℝ] E7)) := by
    have := (hd'.hasFDerivAt.comp w hApull).fderiv
    exact this
  have hR : fderiv ℝ (fun y => pullAlt (A : E7 →L[ℝ] E7) (Theta y)) w =
      (csymCompCLM (k := 4) (A : E7 →L[ℝ] E7)).comp (fderiv ℝ Theta w) := by
    exact (hApull4.comp w hd.hasFDerivAt).fderiv
  rw [hL, hR] at h1
  have := congrArg (fun L => L x) h1
  exact this

theorem fac_csymS1_pull {w : Alt 3} (hw : IsPositive w) (A : E7 ≃L[ℝ] E7) (x : Alt 3) :
    csymS1 (pullAlt (A : E7 →L[ℝ] E7) w) (pullAlt (A : E7 →L[ℝ] E7) x) =
      pullAlt (A : E7 →L[ℝ] E7) (csymS1 w x) := by
  rw [csymS1_apply, csymS1_apply, csn_opTφ_pullAlt hw A, csn_starφ_pullAlt hw A]

theorem fac_csymS2_pull {w : Alt 3} (hw : IsPositive w) (A : E7 ≃L[ℝ] E7) (x : Alt 5) :
    csymS2 (pullAlt (A : E7 →L[ℝ] E7) w) (pullAlt (A : E7 →L[ℝ] E7) x) =
      pullAlt (A : E7 →L[ℝ] E7) (csymS2 w x) := by
  rw [csymS2_apply, csymS2_apply, csn_starφ_pullAlt hw A]

theorem fac_gc_zero (w : Alt 3) (D : Alt 5) (i : Fin 7) :
    csymGc w D 0 0 i = inner2φ w (w.curryLeft (E7.e i)) (-(csymS2 w D)) := by
  unfold csymGc
  rw [csym_inner3_zero_right, add_zero]

theorem fac_gc_pull {w : Alt 3} (hw : IsPositive w) (A : E7 ≃L[ℝ] E7) (D : Alt 5) (i : Fin 7) :
    csymGc (pullAlt (A : E7 →L[ℝ] E7) w) (pullAlt (A : E7 →L[ℝ] E7) D) 0 0 i =
      inner2φ w (w.curryLeft (A (E7.e i))) (-(csymS2 w D)) := by
  rw [fac_gc_zero, fac_csymS2_pull hw A, ← csn_pullAlt_neg, csn_curryLeft_pullAlt,
    csn_inner2φ_pullAlt hw A]
  rfl

theorem fac_vec1_pull (ℓ : E7 →ₗ[ℝ] ℝ) (A : E7 →L[ℝ] E7) :
    csymVec1 (fun i => ℓ (A (E7.e i))) = pullAlt A (csymVec1 (fun i => ℓ (E7.e i))) := by
  ext v
  have hl : ∀ u : E7, ℓ u = ∑ i, E7.coord i u * ℓ (E7.e i) := by
    intro u
    have := congrArg ℓ (E7.eq_sum_e u)
    simp only [map_sum, map_smul, smul_eq_mul] at this
    exact this
  have hv : ∀ (c : Fin 7 → ℝ) (u : Fin 1 → E7), csymVec1 c u = ∑ i, c i * E7.coord i (u 0) := by
    intro c u
    simp only [csymVec1, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rfl
  rw [hv, pullAlt_apply, hv]
  have h1 : ℓ (A (v 0)) = ∑ i, E7.coord i (A (v 0)) * ℓ (E7.e i) := hl _
  have h2 : ℓ (A (v 0)) = ∑ i, ℓ (A (E7.e i)) * E7.coord i (v 0) := by
    have := congrArg (fun u => ℓ (A u)) (E7.eq_sum_e (v 0))
    simp only [map_sum, map_smul, smul_eq_mul] at this
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [← h2]
  exact h1.trans (Finset.sum_congr rfl fun i _ => mul_comm _ _)

noncomputable def facEll (w : Alt 3) (κ : Alt 2) : E7 →ₗ[ℝ] ℝ where
  toFun Z := inner2φ w (w.curryLeft Z) κ
  map_add' Z Z' := by
    simp only [map_add]
    exact csn_inner2φ_add_left w _ _ κ
  map_smul' a Z := by
    simp only [map_smul, RingHom.id_apply, smul_eq_mul]
    exact csn_inner2φ_smul_left w _ κ a

theorem fac_phi0_pull {w : Alt 3} (hw : IsPositive w) (A : E7 ≃L[ℝ] E7) (Z : E7 →L[ℝ] Alt 3) :
    csymPhi0 (pullAlt (A : E7 →L[ℝ] E7) w)
        ((csymCompCLM (A : E7 →L[ℝ] E7)).comp (Z.comp (A : E7 →L[ℝ] E7))) =
      (pullAlt (A : E7 →L[ℝ] E7) (csymPhi0 w Z).1, pullAlt (A : E7 →L[ℝ] E7) (csymPhi0 w Z).2.1,
        pullAlt (A : E7 →L[ℝ] E7) (csymPhi0 w Z).2.2) := by
  have hTh : (csymTh (pullAlt (A : E7 →L[ℝ] E7) w)).comp
      ((csymCompCLM (A : E7 →L[ℝ] E7)).comp (Z.comp (A : E7 →L[ℝ] E7))) =
      (csymCompCLM (A : E7 →L[ℝ] E7)).comp (((csymTh w).comp Z).comp (A : E7 →L[ℝ] E7)) := by
    ext1 v
    exact fac_csymTh_pull hw A _
  have hS1 : (csymS1 (pullAlt (A : E7 →L[ℝ] E7) w)).comp
      ((csymCompCLM (A : E7 →L[ℝ] E7)).comp (Z.comp (A : E7 →L[ℝ] E7))) =
      (csymCompCLM (A : E7 →L[ℝ] E7)).comp (((csymS1 w).comp Z).comp (A : E7 →L[ℝ] E7)) := by
    ext1 v
    simp only [ContinuousLinearMap.comp_apply, csymCompCLM_apply]
    exact fac_csymS1_pull hw A (Z ((A : E7 →L[ℝ] E7) v))
  have e1 := fac_alt_pull (n := 3) (A : E7 →L[ℝ] E7) Z
  have e2 := fac_alt_pull (n := 4) (A : E7 →L[ℝ] E7) ((csymTh w).comp Z)
  have e3 := fac_alt_pull (n := 4) (A : E7 →L[ℝ] E7) ((csymS1 w).comp Z)
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show csymAlt3 _ = pullAlt _ (csymAlt3 _)
    exact e1
  · show csymAlt4 _ = pullAlt _ (csymAlt4 _)
    rw [hTh]
    exact e2
  · show csymVec1 _ = pullAlt _ (csymVec1 _)
    have h5 : csymAlt4 ((csymS1 (pullAlt (A : E7 →L[ℝ] E7) w)).comp
        ((csymCompCLM (A : E7 →L[ℝ] E7)).comp (Z.comp (A : E7 →L[ℝ] E7)))) =
        pullAlt (A : E7 →L[ℝ] E7) (csymAlt4 ((csymS1 w).comp Z)) := by
      rw [hS1]
      exact e3
    rw [h5]
    set D := csymAlt4 ((csymS1 w).comp Z) with hD
    have h6 : csymGc (pullAlt (A : E7 →L[ℝ] E7) w) (pullAlt (A : E7 →L[ℝ] E7) D) 0 0 =
        fun i => facEll w (-(csymS2 w D)) ((A : E7 →L[ℝ] E7) (E7.e i)) :=
      funext fun i => fac_gc_pull hw A D i
    have h7 : csymGc w D 0 0 = fun i => facEll w (-(csymS2 w D)) (E7.e i) :=
      funext fun i => fac_gc_zero w D i
    rw [h6, h7]
    exact fac_vec1_pull (facEll w (-(csymS2 w D))) (A : E7 →L[ℝ] E7)

theorem fac_phi0_sum (w : Alt 3) (c : Fin 7 → ℝ) (Zs : Fin 7 → E7 →L[ℝ] Alt 3) :
    csymPhi0 w (∑ l, c l • Zs l) = ∑ l, c l • csymPhi0 w (Zs l) := by
  have key : ∀ t : Finset (Fin 7), csymPhi0 w (∑ l ∈ t, c l • Zs l) = ∑ l ∈ t, c l • csymPhi0 w (Zs l) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using csymPhi0_zero w
    | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, csymPhi0_add, csymPhi0_smul, ih]
  exact key _


end Existence
end EinsteinSmallDiameter
