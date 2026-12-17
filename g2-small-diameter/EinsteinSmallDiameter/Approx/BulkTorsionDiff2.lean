import EinsteinSmallDiameter.Approx.BulkTorsionFrame

/-!
# Differential of the potentials `c_F ∘ π` on the bulk cover

`bt_mdiff_flat`: for `f : H → ℝ` smooth in the chart `toE6`, `mfderiv f = dH f`; `bt_cvec_eq`: `c_F = 1 + Σ_{F'≠F}h_{F'}`;
`bt_d_cF`: `d(c_F∘π)_p = (θ,e)^* Σ_{F'≠F} (Σ_a E_a h_{F'} e^{a+1})`.
-/

open scoped ContDiff Manifold
open Filter

namespace EinsteinSmallDiameter
namespace Approx
namespace BulkTorsion

open Construction Existence Nil Curv

theorem bt_mdiff_flat (f : H → ℝ) (y : H) (hf : ContDiffAt ℝ ∞ (f ∘ toE6.symm) (toE6 y)) :
    MDifferentiableAt 𝓘(ℝ, E6) 𝓘(ℝ, ℝ) f y ∧ ∀ w : E6, mfderiv 𝓘(ℝ, E6) 𝓘(ℝ, ℝ) f y w = dH f y w := by
  have e : f = (f ∘ toE6.symm) ∘ toE6 := by funext z; simp
  have hg : MDifferentiableAt 𝓘(ℝ, E6) 𝓘(ℝ, ℝ) (f ∘ toE6.symm) (toE6 y) :=
    hf.contMDiffAt.mdifferentiableAt (by simp)
  have h3 : MDifferentiableAt 𝓘(ℝ, E6) 𝓘(ℝ, E6) (toE6 : H → E6) y :=
    (contMDiff_toE6.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)) _
  have hm : MDifferentiableAt 𝓘(ℝ, E6) 𝓘(ℝ, ℝ) f y := by
    rw [e]; exact hg.comp y h3
  refine ⟨hm, fun w => ?_⟩
  rw [mfderiv, if_pos hm]
  have hw : (writtenInExtChartAt 𝓘(ℝ, E6) 𝓘(ℝ, ℝ) y f : E6 → ℝ) = f ∘ toE6.symm := by
    funext z
    show f ((extChartAt 𝓘(ℝ, E6) y).symm z) = f (toE6.symm z)
    rw [extChartAt_symm_toE6]
  rw [hw, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  rfl

theorem famOf_injective : Function.Injective famOf := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [famOf]

theorem bt_cvec_eq (P : Params) (y : H) (F : Fin 4) :
    cvec P y F = 1 + ∑ F' ∈ Finset.univ.erase F, hFi P F' y := by
  have hset : ∀ F : Fin 4, (({Fam.F0, Fam.F3, Fam.F1, Fam.F2} : Finset Fam).erase (famOf F)) =
      (Finset.univ.erase F).image famOf := by
    intro F; fin_cases F <;> decide
  unfold cvec cF
  rw [hset F, Finset.sum_image (fun a _ b _ h => famOf_injective h)]
  rfl


theorem bt_lam_expand (P : Params) (y : H) (l : E6 →L[ℝ] ℝ) (w : E6) :
    l w = ∑ a : Fin 6, eLin P y a w * l (frameVec P y a) := by
  conv_lhs => rw [bt_frame_expand P y w]
  simp [map_sum, map_smul]

theorem bt_d_cF (I : ConstructionInput) (p : BulkCover I.D) (F : Fin 4)
    (hsm : ∀ F', ContDiffAt ℝ ∞ (hFi I.P F' ∘ toE6.symm) (toE6 (bulkProj I.D p))) :
    (atPoint (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, E7)
        (fun q : BulkCover I.D => cvec I.P (bulkProj I.D q) F))) p : Alt 1) =
      pullAlt (cofr I p) (∑ F' ∈ Finset.univ.erase F,
        dhS (fun a => dH (hFi I.P F') (bulkProj I.D p) (frameVec I.P (bulkProj I.D p) a))) := by
  ext v
  have hv : v = ![v 0] := by ext i; fin_cases i; rfl
  have hcflat : ContDiffAt ℝ ∞ ((fun y => cvec I.P y F) ∘ toE6.symm) (toE6 (bulkProj I.D p)) := by
    have : ((fun y => cvec I.P y F) ∘ toE6.symm) =
        fun z => 1 + ∑ F' ∈ Finset.univ.erase F, (hFi I.P F' ∘ toE6.symm) z := by
      funext z; simp [bt_cvec_eq]
    rw [this]
    exact contDiffAt_const.add (ContDiffAt.sum fun F' _ => hsm F')
  obtain ⟨hmd, hmf⟩ := bt_mdiff_flat _ _ hcflat
  have hπ : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E6) (bulkProj I.D) p :=
    (bt_bulkProj_smooth I.D).mdifferentiableAt (by simp)
  have h1 := TauCeti.mextDeriv_ofFunction_apply (I := 𝓘(ℝ, E7))
    (fun q : BulkCover I.D => cvec I.P (bulkProj I.D q) F) p (v 0)
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, E7)) (I' := 𝓘(ℝ, E6)) (I'' := 𝓘(ℝ, ℝ)) p hmd hπ
  have e0 : (atPoint (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, E7)
        (fun q : BulkCover I.D => cvec I.P (bulkProj I.D q) F))) p : Alt 1) v =
      (atPoint (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, E7)
        (fun q : BulkCover I.D => cvec I.P (bulkProj I.D q) F))) p : Alt 1) ![v 0] := congrArg _ hv
  rw [e0]
  refine h1.trans ?_
  have hcomp' : (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, ℝ) (fun q : BulkCover I.D => cvec I.P (bulkProj I.D q) F) p) (v 0) =
      (mfderiv 𝓘(ℝ, E6) 𝓘(ℝ, ℝ) (fun y => cvec I.P y F) (bulkProj I.D p))
        (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E6) (bulkProj I.D) p (v 0)) := congrArg (fun L => L (v 0)) hcomp
  refine hcomp'.trans ?_
  refine (hmf _).trans ?_
  have hsum : dH (fun y => cvec I.P y F) (bulkProj I.D p) =
      ∑ F' ∈ Finset.univ.erase F, dH (hFi I.P F') (bulkProj I.D p) := by
    have hfun : ((fun y => cvec I.P y F) ∘ toE6.symm) =
        fun z => 1 + ∑ F' ∈ Finset.univ.erase F, (hFi I.P F' ∘ toE6.symm) z := by
      funext z; simp [bt_cvec_eq]
    unfold dH
    rw [hfun]
    have hd : HasFDerivAt (fun z => 1 + ∑ F' ∈ Finset.univ.erase F, (hFi I.P F' ∘ toE6.symm) z)
        (∑ F' ∈ Finset.univ.erase F, fderiv ℝ (hFi I.P F' ∘ toE6.symm) (toE6 (bulkProj I.D p)))
        (toE6 (bulkProj I.D p)) :=
      (HasFDerivAt.fun_sum fun F' _ => ((hsm F').differentiableAt (by simp)).hasFDerivAt).const_add 1
    exact hd.fderiv
  refine (congrArg (fun L => L (projD I p (v 0))) hsum).trans ?_
  have hs2 : (∑ F' ∈ Finset.univ.erase F, dH (hFi I.P F') (bulkProj I.D p)) (projD I p (v 0)) =
      ∑ F' ∈ Finset.univ.erase F, dH (hFi I.P F') (bulkProj I.D p) (projD I p (v 0)) := by
    simp [ContinuousLinearMap.sum_apply]
  refine hs2.trans ?_
  simp only [pullAlt_apply, ContinuousAlternatingMap.sum_apply, dhS, ContinuousAlternatingMap.smul_apply,
    bt_e1s_ev, smul_eq_mul]
  refine Finset.sum_congr rfl (fun F' _ => ?_)
  rw [bt_lam_expand I.P (bulkProj I.D p) (dH (hFi I.P F') (bulkProj I.D p)) (projD I p (v 0))]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have := coord_cofr I p a.succ (v 0)
  rw [covAlt_succ] at this
  simp only [this]
  ring

end BulkTorsion
end Approx
end EinsteinSmallDiameter
