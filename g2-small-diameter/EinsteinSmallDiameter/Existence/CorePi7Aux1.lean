import EinsteinSmallDiameter.Existence.CoreFrame
import EinsteinSmallDiameter.Existence.CoreMultiplierDefs
import EinsteinSmallDiameter.Existence.CoreStep1HarmPt
import EinsteinSmallDiameter.Existence.Operators

open scoped ContDiff Manifold Topology RealInnerProductSpace
open Set Bundle

/-!
# Pointwise transport of `α = alphaN η` to the standard form (helper of `CorePi7.lean`)

`vecPt`, `flatPt` are the pointwise bodies of `CorePi7.vecN`, `CorePi7.alphaN` (they agree by `rfl`).
With `Ξ = adaptedMap Y p`: `V♭ = Ξ^*(flat ((1/4) ν(Ξ⁻¹^*η)))` (`flatPt_vecPt`), and the lemmas
`η ∧ φ_N = 4 ∗α` (`wedge_phiN_eq_star_flat`), `∗π₇η = -α ∧ φ_N` (`star_pi7_eq_flat`) follow from the
identities at `φ₀` of `CoreStep1HarmPt`. Also `α = 0 ⇒ π₇η = 0` and `|α| ≤ K|η|`.
-/

namespace EinsteinSmallDiameter
namespace Existence
namespace CorePi7Aux1
open Construction G2 E7 CoreFrame

local notation "𝓘₇" => 𝓘(ℝ, E7)
variable (Y : CoreY)

/-- pointwise `V_η`. -/
noncomputable def vecPt (p : E3 × Y.ah.Y) (η : Alt 3) : E7 :=
  ((frame (phiN Y p)).symm : E7 ≃L[ℝ] E7)
    (∑ m, (altInner3 (pullAlt (((frame (phiN Y p)).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) η)
      (iotaPsi m) / 4) • E7.e m)

/-- pointwise `V♭`. -/
noncomputable def flatPt (p : E3 × Y.ah.Y) (V : E7) : Alt 1 :=
  ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1)
    ((innerSL ℝ ((frame (phiN Y p) : E7 ≃L[ℝ] E7) V)).comp
      ((frame (phiN Y p) : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7))

theorem frame_phiN_rel (p : E3 × Y.ah.Y) :
    ∃ U : E7 ≃L[ℝ] E7, pullAlt (U : E7 →L[ℝ] E7) phi0 = phi0 ∧
      ((frame (phiN Y p) : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) =
        (U : E7 →L[ℝ] E7).comp (adaptedMap Y p : E7 →L[ℝ] E7) := by
  have := cfa_frame_rel (adaptedMap Y p)
  rwa [← phiN_eq_pullAlt_adaptedMap Y p] at this

theorem vecPt_eq (p : E3 × Y.ah.Y) (η : Alt 3) :
    vecPt Y p η = ((adaptedMap Y p).symm : E7 ≃L[ℝ] E7)
      ((1 / 4 : ℝ) • cfaNu (pullAlt (((adaptedMap Y p).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) η)) := by
  obtain ⟨U, hU, hF⟩ := frame_phiN_rel Y p
  have hS : (((frame (phiN Y p)).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) =
      (((adaptedMap Y p).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7).comp (U.symm : E7 →L[ℝ] E7) := by
    have := cfa_frame_symm (adaptedMap Y p) U (by rwa [← phiN_eq_pullAlt_adaptedMap Y p])
    rwa [← phiN_eq_pullAlt_adaptedMap Y p] at this
  unfold vecPt
  rw [hS, pullAlt_comp]
  have h1 : ∑ m, (altInner3 (pullAlt (U.symm : E7 →L[ℝ] E7)
      (pullAlt (((adaptedMap Y p).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) η)) (iotaPsi m) / 4) • E7.e m =
      U ((1 / 4 : ℝ) • cfaNu (pullAlt (((adaptedMap Y p).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) η)) := by
    have := cfa_nu_pullAlt (U.symm) (cfa_stab_symm U hU)
      (pullAlt (((adaptedMap Y p).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) η)
    rw [ContinuousLinearEquiv.symm_symm] at this
    rw [map_smul, ← this]
    conv_rhs => rw [eq_sum_e (((1 / 4 : ℝ)) • cfaNu (pullAlt (U.symm : E7 →L[ℝ] E7)
      (pullAlt (((adaptedMap Y p).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) η)))]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [cfaNu_coord]
    ring_nf
  have hS2 := fun x => congrArg (fun L : E7 →L[ℝ] E7 => L x) hS
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.comp_apply] at hS2
  rw [hS2, h1, ContinuousLinearEquiv.symm_apply_apply]
theorem pullAlt_symm_pullAlt' {k : ℕ} (A : E7 ≃L[ℝ] E7) (x : Alt k) :
    pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (pullAlt (A : E7 →L[ℝ] E7) x) = x := pullAlt_symm_pullAlt A x

theorem flatPt_eq (p : E3 × Y.ah.Y) (V : E7) :
    flatPt Y p V = pullAlt (adaptedMap Y p : E7 →L[ℝ] E7) (flat (adaptedMap Y p V)) := by
  obtain ⟨U, hU, hF⟩ := frame_phiN_rel Y p
  have hF2 := fun x => congrArg (fun L : E7 →L[ℝ] E7 => L x) hF
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.comp_apply] at hF2
  ext v
  show ⟪(frame (phiN Y p) : E7 ≃L[ℝ] E7) V, (frame (phiN Y p) : E7 ≃L[ℝ] E7) (v 0)⟫ =
    ⟪adaptedMap Y p V, adaptedMap Y p (v 0)⟫
  rw [hF2, hF2]
  exact cfa_inner_pres U hU _ _

theorem flatPt_vecPt (p : E3 × Y.ah.Y) (η : Alt 3) :
    flatPt Y p (vecPt Y p η) = pullAlt (adaptedMap Y p : E7 →L[ℝ] E7)
      (flat ((1 / 4 : ℝ) • cfaNu (pullAlt (((adaptedMap Y p).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) η))) := by
  rw [flatPt_eq, vecPt_eq, ContinuousLinearEquiv.apply_symm_apply]

theorem flat_smul' (c : ℝ) (u : E7) : flat (c • u) = c • flat u := by
  ext v
  simp [flat]

theorem pullAlt_wedge' {k l : ℕ} (B : E7 →L[ℝ] E7) (x : Alt k) (y : Alt l) :
    pullAlt B (ContinuousAlternatingMap.wedge x y : Alt (k + l)) =
      ContinuousAlternatingMap.wedge (pullAlt B x) (pullAlt B y) :=
  (ContinuousAlternatingMap.wedge_compContinuousLinearMap B x y).symm

theorem wedge_phiN_eq_star_flat (p : E3 × Y.ah.Y) (ζ : Alt 3) :
    ContinuousAlternatingMap.wedge ζ (phiN Y p) =
      (4 : ℝ) • starφ (phiN Y p) one_add_six (flatPt Y p (vecPt Y p ζ)) := by
  set Ξ : E7 →L[ℝ] E7 := (adaptedMap Y p : E7 →L[ℝ] E7) with hΞ
  set B : E7 →L[ℝ] E7 := ((adaptedMap Y p).symm : E7 →L[ℝ] E7) with hB
  have e1 : ζ = pullAlt Ξ (pullAlt B ζ) := (pullAlt_pullAlt_symm _ _).symm
  have e2 : phiN Y p = pullAlt Ξ phi0 := by rw [phiN_eq_pullAlt_adaptedMap Y p, stdPhi_eq_phi0]
  have hs : starφ (phiN Y p) one_add_six (pullAlt Ξ (flat ((1 / 4 : ℝ) • cfaNu (pullAlt B ζ)))) =
      pullAlt Ξ ((1 / 4 : ℝ) • o7.formHodgeStar (deg7 (show 1 + 6 = 7 from rfl))
        (flat (cfaNu (pullAlt B ζ)))) := by
    rw [starφ_phiN, pullAlt_symm_pullAlt, flat_smul', map_smul]
  rw [flatPt_vecPt, hs]
  have h' : ContinuousAlternatingMap.wedge (pullAlt B ζ) phi0 =
      o7.formHodgeStar (deg7 (show 1 + 6 = 7 from rfl)) (flat (cfaNu (pullAlt B ζ))) :=
    CoreStep1HarmPt.wedge_phi0_eq_star (pullAlt B ζ)
  conv_lhs => rw [e1, e2]
  rw [← pullAlt_wedge' Ξ, h', cfa_pullAlt_smul, smul_smul]
  norm_num

theorem star_pi7_eq_flat (p : E3 × Y.ah.Y) (ζ : Alt 3) :
    starφ (phiN Y p) three_add_four (transport3 (phiN Y p) pi7 ζ) =
      (-1 : ℝ) • ContinuousAlternatingMap.wedge (flatPt Y p (vecPt Y p ζ)) (phiN Y p) := by
  set Ξ : E7 →L[ℝ] E7 := (adaptedMap Y p : E7 →L[ℝ] E7) with hΞ
  set B : E7 →L[ℝ] E7 := ((adaptedMap Y p).symm : E7 →L[ℝ] E7) with hB
  have e2 : phiN Y p = pullAlt Ξ phi0 := by rw [phiN_eq_pullAlt_adaptedMap Y p, stdPhi_eq_phi0]
  rw [(transport_phiN Y p ζ ζ).2.1, starφ_phiN, pullAlt_symm_pullAlt, flatPt_vecPt]
  conv_rhs => rw [e2]
  rw [← pullAlt_wedge' Ξ, ← cfa_pullAlt_smul]
  refine congrArg (pullAlt Ξ) ?_
  have h1 := CoreStep1HarmPt.star_pi7_phi0 (pullAlt B ζ)
  have h2 : CoreStep1HarmPt.alpha0 (pullAlt B ζ) = (-1 : ℝ) • flat ((1 / 4 : ℝ) • cfaNu (pullAlt B ζ)) := by
    unfold CoreStep1HarmPt.alpha0
    rw [CoreStep1HarmPt.star_wedge_phi0_eq, flat_smul', smul_smul]
    norm_num
  rw [h2] at h1
  have h3 : o7.formHodgeStar (deg7 (show 3 + 4 = 7 from rfl)) (pi7 (pullAlt B ζ)) =
      o7.formHodgeStar three_add_four (pi7 (pullAlt B ζ)) := rfl
  rw [← h3, h1, CoreStep1HarmPt.wedgeN_smul_left_form]
  rfl

theorem flat_eq_zero (u : E7) (h : flat u = 0) : u = 0 := by
  have := congrArg (fun a : E7 [⋀^Fin 1]→L[ℝ] ℝ => a ![u]) h
  simp only [flat] at this
  have h2 : ⟪u, u⟫ = 0 := by simpa using this
  exact inner_self_eq_zero.1 h2

theorem norm_flat (u : E7) : ‖flat u‖ = ‖u‖ := by
  simp [flat]

theorem pullAlt_eq_zero_iff {k : ℕ} (A : E7 ≃L[ℝ] E7) (x : Alt k) :
    pullAlt (A : E7 →L[ℝ] E7) x = 0 → x = 0 := by
  intro h
  have := congrArg (pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)) h
  rw [pullAlt_symm_pullAlt] at this
  rw [this]; ext v; simp [pullAlt]

/-- `π₇` at `φ_N` vanishes where `V♭` does. -/
theorem pi7_transport_eq_zero (p : E3 × Y.ah.Y) (ζ : Alt 3)
    (h : flatPt Y p (vecPt Y p ζ) = 0) : transport3 (phiN Y p) pi7 ζ = 0 := by
  rw [flatPt_vecPt] at h
  have h1 := flat_eq_zero _ (pullAlt_eq_zero_iff _ _ h)
  have h2 : cfaNu (pullAlt (((adaptedMap Y p).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) ζ) = 0 := by
    have := congrArg (fun u : E7 => (4 : ℝ) • u) h1
    simpa [smul_smul] using this
  rw [(transport_phiN Y p ζ ζ).2.1, cfa_pi7_eq, h2]
  simp
  ext v; simp [pullAlt]

/-- `cfaNu` as a linear map. -/
noncomputable def nuL : Alt 3 →ₗ[ℝ] E7 where
  toFun := cfaNu
  map_add' x y := by
    apply E7.ext; intro m
    simp only [cfaNu_coord, map_add]
    exact altInner3_add_left x y _
  map_smul' c x := by
    apply E7.ext; intro m
    simp only [cfaNu_coord, RingHom.id_apply, coord_smul]
    exact altInner3_smul_left c x _

theorem formNorm_flatPt_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ (p : E3 × Y.ah.Y) (ζ : Alt 3),
    formNorm (phiN Y p) (flatPt Y p (vecPt Y p ζ)) ≤ K * formNorm (phiN Y p) ζ := by
  have hc : Continuous nuL := LinearMap.continuous_of_finiteDimensional nuL
  let Lc : Alt 3 →L[ℝ] E7 := ⟨nuL, hc⟩
  refine ⟨‖Lc‖ / 4, by positivity, fun p ζ => ?_⟩
  rw [formNorm_phiN, formNorm_phiN, flatPt_vecPt, pullAlt_symm_pullAlt', norm_flat, norm_smul]
  have := Lc.le_opNorm (pullAlt (((adaptedMap Y p).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) ζ)
  have e : Lc (pullAlt (((adaptedMap Y p).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) ζ) =
      cfaNu (pullAlt (((adaptedMap Y p).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) ζ) := rfl
  rw [e] at this
  rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1 / 4)]
  nlinarith [norm_nonneg (cfaNu (pullAlt (((adaptedMap Y p).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) ζ))]

end CorePi7Aux1
end Existence
end EinsteinSmallDiameter
