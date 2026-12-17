import EinsteinSmallDiameter.Approx.ExtGammaDefsU
import EinsteinSmallDiameter.Construction.NearPlaneDoubledAux5
import TauCeti.Analysis.Calculus.ContDiff.ContinuousAlternatingMap

open scoped ContDiff Manifold ENNReal
open Filter Metric Set TauCeti

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel Models
open EndDefs

section K1
open NPD6

theorem compCLM_comp_X1 {n : ℕ} {D E' F' : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] (α : F' [⋀^Fin n]→L[ℝ] ℝ) (L : E' →L[ℝ] F')
    (M : D →L[ℝ] E') :
    (α.compContinuousLinearMap L).compContinuousLinearMap M = α.compContinuousLinearMap (L.comp M) := by
  ext v; simp [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def]

/-- the pull-back of a form of `NX` by the homotopy -/
noncomputable def omgK_X1 {k : ℕ} (om : NX → NX [⋀^Fin k]→L[ℝ] ℝ) (q : (NX) × ℝ) : (NX × ℝ) [⋀^Fin k]→L[ℝ] ℝ :=
  (om (Hm q)).compContinuousLinearMap (Hlin q)

theorem integrand_eq_K_X1 {k : ℕ} (om : NX → NX [⋀^Fin (k + 1)]→L[ℝ] ℝ) (x : NX) (t : ℝ) :
    ((omgK_X1 om (x, t)).curryLeft (0, 1)).compContinuousLinearMap (ContinuousLinearMap.inl ℝ NX ℝ) =
      ((om (x.1, t • x.2)).curryLeft (0, x.2)).compContinuousLinearMap (mDil t) := by
  ext v
  simp only [omgK_X1, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply]
  have hHm : Hm (x, t) = (x.1, t • x.2) := rfl
  rw [hHm]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [Hlin]
  · simp [Hlin, mDil]
    rfl

theorem cyl_eq_K_X1 {k : ℕ} (om : NX → NX [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    cylinderHomotopy (omgK_X1 om) = endRadialK om := by
  funext x
  unfold cylinderHomotopy endRadialK
  refine intervalIntegral.integral_congr fun t _ => ?_
  exact integrand_eq_K_X1 om x t

theorem omgK_contDiffOn_X1 {k : ℕ} (om : NX → NX [⋀^Fin k]→L[ℝ] ℝ) (ρ : ℝ)
    (hom : ContDiffOn ℝ 2 om (sBall E3 E3 ρ)) :
    ContDiffOn ℝ 1 (omgK_X1 om) (sBall E3 E3 ρ ×ˢ Icc (0 : ℝ) 1) := by
  have hmaps : MapsTo Hm (sBall E3 E3 ρ ×ˢ Icc (0 : ℝ) 1) (sBall E3 E3 ρ) := by
    rintro ⟨p, t⟩ ⟨hp, ht⟩
    simp only [sBall, Hm, Set.mem_ofPred_eq, norm_smul] at hp ⊢
    have h0 : 0 ≤ ‖p.2‖ := norm_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg ht.1]
    nlinarith [ht.2, ht.1]
  have h1 := ((ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM (𝕜 := ℝ) (E := NX × ℝ) (F := NX)
    (G := ℝ) (ι := Fin k) 1).comp (contDiff_Hlin.of_le (by simp) : ContDiff ℝ 1 (Hlin : NX × ℝ → _)))
  have h2 : ContDiffOn ℝ 1 (fun q : NX × ℝ => om (Hm q)) (sBall E3 E3 ρ ×ˢ Icc (0 : ℝ) 1) :=
    (hom.of_le (by norm_num)).comp (contDiff_Hm.of_le (by simp) : ContDiff ℝ 1 (Hm : NX × ℝ → NX)).contDiffOn hmaps
  exact h1.contDiffOn.clm_apply h2

theorem extDerivWithin_omgK_X1 {k : ℕ} (om : NX → NX [⋀^Fin k]→L[ℝ] ℝ) (ρ : ℝ)
    (hom : ContDiffOn ℝ 2 om (sBall E3 E3 ρ)) (q : NX × ℝ) (hq : q ∈ sBall E3 E3 ρ ×ˢ Icc (0 : ℝ) 1) :
    extDerivWithin (omgK_X1 om) (sBall E3 E3 ρ ×ˢ Icc (0 : ℝ) 1) q = omgK_X1 (extDeriv om) q := by
  have hU : UniqueDiffOn ℝ (sBall E3 E3 ρ ×ˢ Icc (0 : ℝ) 1) :=
    (isOpen_sBall ρ).uniqueDiffOn.prod uniqueDiffOn_Icc_zero_one
  have hmaps : MapsTo Hm (sBall E3 E3 ρ ×ˢ Icc (0 : ℝ) 1) (sBall E3 E3 ρ) := by
    rintro ⟨p, t⟩ ⟨hp, ht⟩
    simp only [sBall, Hm, Set.mem_ofPred_eq, norm_smul] at hp ⊢
    have h0 : 0 ≤ ‖p.2‖ := norm_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg ht.1]
    nlinarith [ht.2, ht.1]
  have hxc : q ∈ closure (interior (sBall E3 E3 ρ ×ˢ Icc (0 : ℝ) 1)) := by
    rw [interior_prod_eq, (isOpen_sBall ρ).interior_eq, interior_Icc, closure_prod_eq, closure_Ioo zero_ne_one]
    exact ⟨subset_closure hq.1, hq.2⟩
  have hGd : DifferentiableWithinAt ℝ om (sBall E3 E3 ρ) (Hm q) :=
    (hom.differentiableOn (by norm_num) _ (hmaps hq)).mono (subset_refl _)
  have key := extDerivWithin_pullback (r := ∞) (f := Hm) (s := sBall E3 E3 ρ ×ˢ Icc (0 : ℝ) 1) hGd
    (contDiff_Hm.contDiffWithinAt) (by simp [minSmoothness_of_isRCLikeNormedField]) hU hxc hq hmaps
  have hfd : ∀ x ∈ sBall E3 E3 ρ ×ˢ Icc (0 : ℝ) 1, fderivWithin ℝ Hm (sBall E3 E3 ρ ×ˢ Icc (0 : ℝ) 1) x = Hlin x :=
    fun x hx => ((hasFDerivAt_Hm x).hasFDerivWithinAt).fderivWithin (hU x hx)
  have e : EqOn (fun x => (om (Hm x)).compContinuousLinearMap (fderivWithin ℝ Hm (sBall E3 E3 ρ ×ˢ Icc (0 : ℝ) 1) x))
      (omgK_X1 om) (sBall E3 E3 ρ ×ˢ Icc (0 : ℝ) 1) := fun x hx => by simp only [hfd x hx, omgK_X1]
  rw [extDerivWithin_congr' e hq] at key
  rw [key, extDerivWithin_of_isOpen (isOpen_sBall ρ) (hmaps hq)]
  unfold omgK_X1
  rw [hfd q hq]

theorem endRadialK_homotopy_on_X1 {k : ℕ} (om : NX → NX [⋀^Fin (k + 1)]→L[ℝ] ℝ) (ρ : ℝ)
    (hom : ContDiffOn ℝ 2 om {p : NX | ‖p.2‖ < ρ}) (q : NX) (hq : ‖q.2‖ < ρ) :
    om q - (om (q.1, 0)).compContinuousLinearMap (mDil 0) =
      extDeriv (endRadialK om) q + endRadialK (extDeriv om) q := by
  have hs : q ∈ sBall E3 E3 ρ := hq
  have key := Convex.extDerivWithin_cylinderHomotopy_add_cylinderHomotopy_extDerivWithin
    (convex_sBall (V := E3) (W := E3) ρ) (isOpen_sBall ρ).uniqueDiffOn (omgK_contDiffOn_X1 om ρ hom) hs
  rw [extDerivWithin_of_isOpen (isOpen_sBall ρ) hs, cyl_eq_K_X1] at key
  have h2 : cylinderHomotopy (extDerivWithin (omgK_X1 om) (sBall E3 E3 ρ ×ˢ Icc (0 : ℝ) 1)) q =
      endRadialK (extDeriv om) q := by
    rw [← cyl_eq_K_X1]
    exact cylinderHomotopy_congr fun t ht => extDerivWithin_omgK_X1 om ρ hom (q, t) ⟨hs, ht⟩
  rw [h2] at key
  rw [key]
  have e1 : omgK_X1 om (q, 1) = (om q).compContinuousLinearMap (Hlin (q, 1)) := by
    unfold omgK_X1; simp [Hm]
  have e0 : omgK_X1 om (q, 0) = (om (q.1, 0)).compContinuousLinearMap (Hlin (q, 0)) := by
    unfold omgK_X1; simp [Hm]
  have h1' : (Hlin (q, 1)).comp (ContinuousLinearMap.inl ℝ NX ℝ) = ContinuousLinearMap.id ℝ NX := by
    ext v <;> simp [Hlin]
  have h0' : (Hlin (q, 0)).comp (ContinuousLinearMap.inl ℝ NX ℝ) = mDil 0 := by
    ext v <;> simp [Hlin, mDil]
  rw [e1, e0, compCLM_comp_X1, compCLM_comp_X1, h1', h0']
  congr 1

end K1

end Approx
end EinsteinSmallDiameter
