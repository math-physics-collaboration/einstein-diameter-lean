import EinsteinSmallDiameter.Approx.VerifyAuxK1
import EinsteinSmallDiameter.Approx.Maps

/-!
# Helpers for `exists_kernelForms`, part 2

* `kmfderiv_aff`, `kmpullback_eta`: a map of `H` affine in the chart acts on `ηⁱ` by `ρ^*ηⁱ = sᵢηⁱ` (rough forms);
* `ktheta_pull`, `kcoframe_pull`: `(g•)^*θ̃ = w(g)θ̃`, `(g•)^*eⁱ = sᵢeⁱ` on the bulk cover;
* `kcut_contMDiff`: the factor `1 − χ(r/2R) = smoothTransition(r/(2R) − 1)` is smooth on the bulk cover (near `r < L_T/4`
  `r = r_P` for one plane, `tubes_disjoint`; for `r > 4R` it is `1`).
-/

open scoped ContDiff Manifold
open Bundle

namespace EinsteinSmallDiameter
namespace Approx
open Construction Nil

/-- `mfderiv` of a map of `H` that is affine in the chart `toE6`. -/
theorem kmfderiv_aff (ρ : H → H) (A : E6 →L[ℝ] E6) (b : E6)
    (h : ∀ z, toE6 (ρ z) = A (toE6 z) + b) (y : H) :
    MDifferentiableAt 𝓘(ℝ, E6) 𝓘(ℝ, E6) ρ y ∧
      ∀ v : E6, mfderiv 𝓘(ℝ, E6) 𝓘(ℝ, E6) ρ y v = A v := by
  have e : ρ = toE6.symm ∘ (fun w : E6 => A w + b) ∘ toE6 := by
    funext z
    apply toE6.injective
    simp [h]
  have h1 : MDifferentiableAt 𝓘(ℝ, E6) 𝓘(ℝ, E6) (toE6.symm : E6 → H)
      ((fun w : E6 => A w + b) (toE6 y)) :=
    (contMDiff_toE6_symm.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)) _
  have h2 : MDifferentiableAt 𝓘(ℝ, E6) 𝓘(ℝ, E6) (fun w : E6 => A w + b) (toE6 y) :=
    ((A.contDiff.add contDiff_const).contMDiff.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)) _
  have h3 : MDifferentiableAt 𝓘(ℝ, E6) 𝓘(ℝ, E6) (toE6 : H → E6) y :=
    (contMDiff_toE6.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)) _
  have hm : MDifferentiableAt 𝓘(ℝ, E6) 𝓘(ℝ, E6) ρ y := by
    rw [e]
    exact h1.comp y (h2.comp y h3)
  refine ⟨hm, fun v ↦ ?_⟩
  rw [mfderiv, if_pos hm]
  have hw : (writtenInExtChartAt 𝓘(ℝ, E6) 𝓘(ℝ, E6) y ρ : E6 → E6) = fun w => A w + b := by
    funext w
    show toE6 (ρ ((extChartAt 𝓘(ℝ, E6) y).symm w)) = A w + b
    rw [extChartAt_symm_toE6, h]
    simp
  rw [hw]
  have hd : fderivWithin ℝ (fun w : E6 => A w + b) (Set.range 𝓘(ℝ, E6)) (toE6 y) = A := by
    rw [ModelWithCorners.range_eq_univ, fderivWithin_univ]
    exact (A.hasFDerivAt.add_const b).fderiv
  exact congrArg (fun L : E6 →L[ℝ] E6 => L v) hd

/-- A map `ρ` with `EtaSigns` is differentiable and `ρ^* ηⁱ = sᵢ ηⁱ` as rough forms on `H`. -/
theorem kmpullback_eta {ρ : Equiv.Perm H} {s : Fin 6 → ℝ} (h : EtaSigns ρ s) (i : Fin 6) :
    TauCeti.mpullback 𝓘(ℝ, E6) 𝓘(ℝ, E6) (ρ : H → H) (eta i) = s i • eta i ∧
      MDifferentiable 𝓘(ℝ, E6) 𝓘(ℝ, E6) (ρ : H → H) := by
  obtain ⟨f, hf, hs⟩ := h
  set A : E6 →L[ℝ] E6 := LinearMap.toContinuousLinearMap f.linear with hA
  have hz : ∀ z, toE6 (ρ z) = A (toE6 z) + f 0 := by
    intro z
    have := f.decomp
    rw [hf z]
    have h2 := congrFun this (toE6 z)
    simpa [hA] using h2
  have hd := fun y ↦ kmfderiv_aff (ρ : H → H) A (f 0) hz y
  refine ⟨?_, fun y ↦ (hd y).1⟩
  funext y
  ext v
  have hv : v = ![v 0] := by ext j; fin_cases j; rfl
  rw [hv]
  rw [TauCeti.mpullback_apply]
  show (eta i (ρ y)) (fun j ↦ mfderiv 𝓘(ℝ, E6) 𝓘(ℝ, E6) (ρ : H → H) y (![v 0] j)) = (s i • eta i y) ![v 0]
  have e1 : (fun j : Fin 1 ↦ mfderiv 𝓘(ℝ, E6) 𝓘(ℝ, E6) (ρ : H → H) y (![v 0] j)) =
      ![f.linear (v 0)] := by
    funext j; fin_cases j
    exact (hd y).2 (v 0)
  rw [e1]
  show etaLin (ρ y) i (f.linear (v 0)) = s i * etaLin y i (v 0)
  exact hs i y (v 0)

section Cover

variable {P : Params} {F : TauCeti.SmoothForm 𝓘(ℝ, E6) HcircOpens ℝ 2} (D : BulkDatum P F)

theorem kbulkProj_mdiff : MDifferentiable 𝓘(ℝ, E7) 𝓘(ℝ, E6) (bulkProj D) :=
  ((contMDiff_subtypeVal.comp (D.proj_smooth.comp contMDiff_subtypeVal) :
    ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E6) ∞ (bulkProj D))).mdifferentiable (by simp)

theorem ksmul_mdiff (g : Pihat) :
    MDifferentiable 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun p : BulkCover D => g • p) :=
  ((bulk_contMDiffConstSMul D).contMDiff_const_smul g).mdifferentiable (by simp)

theorem kbulkProj_smul (g : Pihat) :
    bulkProj D ∘ (fun p : BulkCover D => g • p) = (g.1 : H → H) ∘ bulkProj D := by
  funext p
  simp [bulkProj, D.proj_lift, Function.comp]

/-- `(g•)^*θ̃ = w(g) θ̃`. -/
theorem ktheta_pull (g : Pihat) :
    TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun p : BulkCover D => g • p) (thetaCover D).val =
      (((wPihat g : ℤˣ) : ℤ) : ℝ) • (thetaCover D).val := by
  have hv : MDifferentiable 𝓘(ℝ, E7) 𝓘(ℝ, E7) (Subtype.val : BulkCover D → D.P) :=
    (contMDiff_subtypeVal (n := ∞) : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞
      (Subtype.val : BulkCover D → D.P)).mdifferentiable (by simp)
  have hl : MDifferentiable 𝓘(ℝ, E7) 𝓘(ℝ, E7) (D.lift g) :=
    (D.lift_smooth g).mdifferentiable (by simp)
  have e0 : TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (D.lift g) D.θ.val =
      (((wPihat g : ℤˣ) : ℤ) : ℝ) • D.θ.val := by
    funext x
    exact TauCeti.SmoothForm.mpullback_apply_eq_smul_of_mpullback_eq_smul (D.lift_θ g) x
  have e1 : (Subtype.val : BulkCover D → D.P) ∘ (fun p : BulkCover D => g • p) =
      D.lift g ∘ (Subtype.val : BulkCover D → D.P) := by
    funext p; rfl
  show TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun p : BulkCover D => g • p)
      (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (Subtype.val : BulkCover D → D.P) D.θ.val) =
    (((wPihat g : ℤˣ) : ℤ) : ℝ) • TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (Subtype.val : BulkCover D → D.P) D.θ.val
  rw [← TauCeti.mpullback_comp (ksmul_mdiff D g) hv, e1, TauCeti.mpullback_comp hv hl, e0,
    TauCeti.mpullback_smul]

/-- `(g•)^*e^i = s_i e^i` when `g` acts on the coframe of `H` with the signs `s`. -/
theorem kcoframe_pull (g : Pihat) {s : Fin 6 → ℝ} (hs : EtaSigns g.1 s) (i : Fin 6) :
    TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun p : BulkCover D => g • p) (coframeCover D i) =
      s i • coframeCover D i := by
  obtain ⟨he, hρ⟩ := kmpullback_eta hs i
  have hc : TauCeti.mpullback 𝓘(ℝ, E6) 𝓘(ℝ, E6) (g.1 : H → H) (coframe P i) = s i • coframe P i := by
    unfold coframe
    rw [TauCeti.mpullback_smul, he, smul_comm]
  show TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun p : BulkCover D => g • p)
      (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E6) (bulkProj D) (coframe P i)) =
    s i • TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E6) (bulkProj D) (coframe P i)
  rw [← TauCeti.mpullback_comp (ksmul_mdiff D g) (kbulkProj_mdiff D), kbulkProj_smul,
    TauCeti.mpullback_comp (kbulkProj_mdiff D) hρ, hc, TauCeti.mpullback_smul]

end Cover


/-- `Q_p(v) = X₁² + X₂² + X₃²` of the plane `p` is a polynomial in the coordinates `v`. -/
theorem kQplane_contDiff (L2 L3 LT : ℝ) (p : PlaneIdx) :
    ContDiff ℝ ∞ (fun v : E6 =>
      (Xpl L2 L3 LT p (toE6.symm v)).1 ^ 2 + (Xpl L2 L3 LT p (toE6.symm v)).2.1 ^ 2 +
        (Xpl L2 L3 LT p (toE6.symm v)).2.2 ^ 2) := by
  simp only [Xpl_fst, Xpl_snd, Xpl_thd]
  have c0 : ContDiff ℝ ∞ (fun v : E6 => v 0) := (EuclideanSpace.proj (0 : Fin 6) : E6 →L[ℝ] ℝ).contDiff
  have c1 : ContDiff ℝ ∞ (fun v : E6 => v 1) := (EuclideanSpace.proj (1 : Fin 6) : E6 →L[ℝ] ℝ).contDiff
  have c2 : ContDiff ℝ ∞ (fun v : E6 => v 2) := (EuclideanSpace.proj (2 : Fin 6) : E6 →L[ℝ] ℝ).contDiff
  have c3 : ContDiff ℝ ∞ (fun v : E6 => v 3) := (EuclideanSpace.proj (3 : Fin 6) : E6 →L[ℝ] ℝ).contDiff
  have c4 : ContDiff ℝ ∞ (fun v : E6 => v 4) := (EuclideanSpace.proj (4 : Fin 6) : E6 →L[ℝ] ℝ).contDiff
  have c5 : ContDiff ℝ ∞ (fun v : E6 => v 5) := (EuclideanSpace.proj (5 : Fin 6) : E6 →L[ℝ] ℝ).contDiff
  rcases p with ⟨F, a, b, c, hpar⟩
  cases F
  · simp only [Phi_inv_F0, sy1, sy2, sy3, sy4, sy5, sy6]; fun_prop
  · simp only [Phi_inv_F3, Phi3inv, sy1, sy2, sy3, sy4, sy5, sy6]; fun_prop
  · simp only [Phi_inv_F1, Phi1inv, sy1, sy2, sy3, sy4, sy5, sy6]; fun_prop
  · simp only [Phi_inv_F2, Phi2inv, sy1, sy2, sy3, sy4, sy5, sy6]; fun_prop

/-- `r_P` is smooth where it is positive. -/
theorem krPlane_contMDiffAt (L2 L3 LT : ℝ) (p : PlaneIdx) (y : H) (hy : 0 < rPlane L2 L3 LT p y) :
    ContMDiffAt 𝓘(ℝ, E6) 𝓘(ℝ, ℝ) ∞ (rPlane L2 L3 LT p) y := by
  have hQ := kQplane_contDiff L2 L3 LT p
  have e : rPlane L2 L3 LT p = (fun w : E6 => Real.sqrt ((Xpl L2 L3 LT p (toE6.symm w)).1 ^ 2 +
      (Xpl L2 L3 LT p (toE6.symm w)).2.1 ^ 2 + (Xpl L2 L3 LT p (toE6.symm w)).2.2 ^ 2)) ∘ toE6 := by
    funext z; simp [rPlane]
  rw [e]
  have hne : ((Xpl L2 L3 LT p (toE6.symm (toE6 y))).1 ^ 2 +
      (Xpl L2 L3 LT p (toE6.symm (toE6 y))).2.1 ^ 2 + (Xpl L2 L3 LT p (toE6.symm (toE6 y))).2.2 ^ 2) ≠ 0 := by
    rw [toE6.symm_apply_apply]
    intro h
    have : rPlane L2 L3 LT p y = 0 := by rw [rPlane, h, Real.sqrt_zero]
    linarith
  have h1 : ContDiffAt ℝ ∞ (fun w : E6 => Real.sqrt ((Xpl L2 L3 LT p (toE6.symm w)).1 ^ 2 +
      (Xpl L2 L3 LT p (toE6.symm w)).2.1 ^ 2 + (Xpl L2 L3 LT p (toE6.symm w)).2.2 ^ 2)) (toE6 y) :=
    hQ.contDiffAt.sqrt hne
  exact h1.contMDiffAt.comp y (contMDiff_toE6.contMDiffAt)

/-- Near a point with `r < L_T/4`, `r = r_P` for a single plane `P`. -/
theorem krmin_eq_rPlane {L2 L3 LT : ℝ} (hT : 0 < LT) (h2 : 4 * LT ≤ L2) (h3 : 4 * LT ≤ L3)
    (p : PlaneIdx) (z : H) (hz : rPlane L2 L3 LT p z < LT / 4) :
    rmin L2 L3 LT z = rPlane L2 L3 LT p z := by
  refine le_antisymm (rmin_le_rPlane L2 L3 LT p z) (le_ciInf fun q ↦ ?_)
  by_cases hpq : q = p
  · rw [hpq]
  · have : ¬ rPlane L2 L3 LT q z < LT / 4 := fun hq ↦ (tubes_disjoint hT h2 h3 (fun h ↦ hpq h.symm) z hz hq).elim
    exact hz.le.trans (not_lt.mp this)

/-- The cut-off factor `smoothTransition (r/(2R) − 1) = 1 − χ(r/2R)` is smooth on `{r > R}` of `H`. -/
theorem kcut_contMDiffAt_H (P : Params) (y : H) (hy : P.R < rmin P.L2 P.L3 P.LT y) :
    ContMDiffAt 𝓘(ℝ, E6) 𝓘(ℝ, ℝ) ∞
      (fun z : H ↦ Real.smoothTransition (rmin P.L2 P.L3 P.LT z / (2 * P.R) - 1)) y := by
  have hR := P.R_pos
  have hc := continuous_rmin P.L2_pos P.L3_pos P.LT_pos
  by_cases h4 : 4 * P.R < rmin P.L2 P.L3 P.LT y
  · have hev : ∀ᶠ z in nhds y, 4 * P.R < rmin P.L2 P.L3 P.LT z :=
      (isOpen_lt continuous_const hc).mem_nhds h4
    refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hev] with z hz
    rw [Real.smoothTransition.one_of_one_le]
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    linarith
  · push Not at h4
    have hlt : rmin P.L2 P.L3 P.LT y < P.LT / 4 := by linarith [P.R_lt_LT]
    obtain ⟨p, hp⟩ := exists_lt_of_ciInf_lt (show (⨅ q : PlaneIdx, rPlane P.L2 P.L3 P.LT q y) < P.LT / 4 from hlt)
    have hev : ∀ᶠ z in nhds y, rPlane P.L2 P.L3 P.LT p z < P.LT / 4 :=
      (isOpen_lt (continuous_rPlane P.L2 P.L3 P.LT p) continuous_const).mem_nhds hp
    have hpos : 0 < rPlane P.L2 P.L3 P.LT p y :=
      lt_of_lt_of_le (lt_trans hR hy) (rmin_le_rPlane P.L2 P.L3 P.LT p y)
    have hsm : ContMDiffAt 𝓘(ℝ, E6) 𝓘(ℝ, ℝ) ∞
        (fun z : H ↦ Real.smoothTransition (rPlane P.L2 P.L3 P.LT p z / (2 * P.R) - 1)) y := by
      have h1 : ContDiffAt ℝ ∞ (fun t : ℝ ↦ Real.smoothTransition (t / (2 * P.R) - 1)) (rPlane P.L2 P.L3 P.LT p y) :=
        (Real.smoothTransition.contDiff.comp ((contDiff_id.div_const _).sub contDiff_const)).contDiffAt
      exact h1.contMDiffAt.comp y (krPlane_contMDiffAt P.L2 P.L3 P.LT p y hpos)
    refine hsm.congr_of_eventuallyEq ?_
    filter_upwards [hev] with z hz
    rw [krmin_eq_rPlane P.LT_pos P.L2_ge P.L3_ge p z hz]

section Cover3

variable {P : Params} {F : TauCeti.SmoothForm 𝓘(ℝ, E6) HcircOpens ℝ 2} (D : BulkDatum P F)

/-- The cut-off factor is smooth on the bulk cover. -/
theorem kcut_contMDiff :
    ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, ℝ) ∞ (fun p : BulkCover D ↦
      Real.smoothTransition (rmin P.L2 P.L3 P.LT (bulkProj D p) / (2 * P.R) - 1)) := by
  intro p
  have hb : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E6) ∞ (bulkProj D) :=
    contMDiff_subtypeVal.comp (D.proj_smooth.comp contMDiff_subtypeVal)
  have hp : P.R < rmin P.L2 P.L3 P.LT (bulkProj D p) := p.2
  exact (kcut_contMDiffAt_H P (bulkProj D p) hp).comp p (hb p)

end Cover3

end Approx
end EinsteinSmallDiameter
