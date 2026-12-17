import EinsteinSmallDiameter.Existence.GaugeOperators

/-!
# Helpers of `CoreFrame.lean`: frame independence of `π₁, π₇, 𝖲, 𝖳, ⟨,⟩₃, ∗`

For `U` in the stabiliser of `φ₀` (an isometry fixing `ψ₀`, of determinant one): `U^*` commutes with
`π₁`, `π₇` (`cfa_pi7_stab`: `π₇ η = (1/4) ι_{ν η}ψ₀` with `ν(U^*η) = U⁻¹ν(η)`), `𝖲`, `𝖳`, `∗₀`;
`cfa_tr_eq`, `cfa_in_eq`: a transported operator / inner product does not depend on the frame.
(Copies, under file-specific names, of the corresponding lemmas of `ChartSystemAuxNat.lean`, plus `π₇`, `𝖲`.)
-/

open scoped ContDiff Manifold RealInnerProductSpace
namespace EinsteinSmallDiameter
namespace Existence
open G2 E7

theorem cfa_pullAlt_add {k : ℕ} (B : E7 →L[ℝ] E7) (a b : Alt k) :
    pullAlt B (a + b) = pullAlt B a + pullAlt B b := by ext v; rfl

theorem cfa_pullAlt_smul {k : ℕ} (B : E7 →L[ℝ] E7) (c : ℝ) (a : Alt k) :
    pullAlt B (c • a) = c • pullAlt B a := by ext v; rfl

theorem cfa_pullAlt_neg {k : ℕ} (B : E7 →L[ℝ] E7) (a : Alt k) :
    pullAlt B (-a) = -pullAlt B a := by ext v; rfl

theorem cfa_pullAlt_sum {k : ℕ} (B : E7 →L[ℝ] E7) (f : Fin 7 → Alt k) :
    pullAlt B (∑ m, f m) = ∑ m, pullAlt B (f m) := by
  ext v
  simp [pullAlt_apply]

theorem cfa_altInner3_comm (η ζ : Alt 3) : altInner3 η ζ = altInner3 ζ η := by
  unfold altInner3
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem cfa_altInner3_add_right (η ζ ζ' : Alt 3) :
    altInner3 η (ζ + ζ') = altInner3 η ζ + altInner3 η ζ' := by
  rw [cfa_altInner3_comm, altInner3_add_left, cfa_altInner3_comm ζ, cfa_altInner3_comm ζ']

theorem cfa_altInner3_smul_right (c : ℝ) (η ζ : Alt 3) :
    altInner3 η (c • ζ) = c * altInner3 η ζ := by
  rw [cfa_altInner3_comm, altInner3_smul_left, cfa_altInner3_comm]

theorem cfa_altInner3_sum_right (η : Alt 3) (f : Fin 7 → Alt 3) :
    altInner3 η (∑ m, f m) = ∑ m, altInner3 η (f m) := by
  rw [cfa_altInner3_comm, altInner3_sum_left]
  exact Finset.sum_congr rfl fun m _ => cfa_altInner3_comm _ _

/-- `ι_v f` is linear in `v` (for an abstract `4`-form `f`). -/
theorem cfa_curryLeft_sum (f : Alt 4) (v : E7) : f.curryLeft v = ∑ a, coord a v • f.curryLeft (e a) := by
  conv_lhs => rw [eq_sum_e v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul]

/-- `ι_v ψ₀` is linear in `v`: `ι_v ψ₀ = ∑ₐ vₐ ι_{eₐ}ψ₀`. -/
theorem cfa_iota_sum (v : E7) : psi0.curryLeft v = ∑ a, coord a v • iotaPsi a :=
  cfa_curryLeft_sum psi0 v

/-- The vector `ν(η) = (⟪η, ι_{eₘ}ψ₀⟫₃)ₘ`, so that `π₇ η = (1/4) ι_{ν η}ψ₀`. -/
noncomputable def cfaNu (η : Alt 3) : E7 := ofFun fun m => altInner3 η (iotaPsi m)

theorem cfaNu_coord (η : Alt 3) (m : Fin 7) : coord m (cfaNu η) = altInner3 η (iotaPsi m) := by
  unfold cfaNu
  rw [coord_ofFun]

theorem cfa_altInner3_iota (η : Alt 3) (v : E7) :
    altInner3 η (psi0.curryLeft v) = ∑ m, coord m v * coord m (cfaNu η) := by
  rw [cfa_iota_sum, cfa_altInner3_sum_right]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [cfa_altInner3_smul_right, cfaNu_coord]

theorem cfa_pi7_eq (η : Alt 3) : pi7 η = (1 / 4 : ℝ) • psi0.curryLeft (cfaNu η) := by
  rw [cfa_iota_sum, pi7, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [cfaNu_coord, smul_smul]
  congr 1
  ring

theorem cfa_inner_pres (U : E7 ≃L[ℝ] E7) (hU : pullAlt (U : E7 →L[ℝ] E7) phi0 = phi0) (u v : E7) :
    ⟪U u, U v⟫ = ⟪u, v⟫ := by
  have hn := norm_apply_of_pullAlt_phi0 U hU
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two u v,
    ← map_add, hn, hn, hn]

theorem cfa_nu_pullAlt (U : E7 ≃L[ℝ] E7) (hU : pullAlt (U : E7 →L[ℝ] E7) phi0 = phi0) (η : Alt 3) :
    cfaNu (pullAlt (U : E7 →L[ℝ] E7) η) = U.symm (cfaNu η) := by
  have hpsi := pullAlt_psi0_of_pullAlt_phi0 U hU
  apply E7.ext
  intro a
  have h1 : coord a (cfaNu (pullAlt (U : E7 →L[ℝ] E7) η)) =
      altInner3 (pullAlt (U : E7 →L[ℝ] E7) η) (iotaPsi a) := cfaNu_coord _ _
  have h2 : iotaPsi a = pullAlt (U : E7 →L[ℝ] E7) (psi0.curryLeft (U (e a))) := by
    rw [pullAlt_iotaPsi U hpsi, ContinuousLinearEquiv.symm_apply_apply]
    rfl
  rw [h1, h2, altInner3_pullAlt_of_isometry U (norm_apply_of_pullAlt_phi0 U hU), cfa_altInner3_iota,
    ← E7.inner_eq]
  have h3 : ⟪U (e a), cfaNu η⟫ = ⟪e a, U.symm (cfaNu η)⟫ := by
    conv_lhs => rw [← U.apply_symm_apply (cfaNu η)]
    exact cfa_inner_pres U hU _ _
  rw [h3, inner_e_left]

theorem cfa_pi7_stab (U : E7 ≃L[ℝ] E7) (hU : pullAlt (U : E7 →L[ℝ] E7) phi0 = phi0) (η : Alt 3) :
    pullAlt (U : E7 →L[ℝ] E7) (pi7 η) = pi7 (pullAlt (U : E7 →L[ℝ] E7) η) := by
  rw [cfa_pi7_eq, cfa_pi7_eq, cfa_pullAlt_smul, cfa_nu_pullAlt U hU,
    pullAlt_iotaPsi U (pullAlt_psi0_of_pullAlt_phi0 U hU)]

theorem cfa_pi1_stab (U : E7 ≃L[ℝ] E7) (hU : pullAlt (U : E7 →L[ℝ] E7) phi0 = phi0) (η : Alt 3) :
    pullAlt (U : E7 →L[ℝ] E7) (pi1 η) = pi1 (pullAlt (U : E7 →L[ℝ] E7) η) :=
  (pi1_pullAlt U (norm_apply_of_pullAlt_phi0 U hU) hU η).symm

theorem cfa_opS_stab (U : E7 ≃L[ℝ] E7) (hU : pullAlt (U : E7 →L[ℝ] E7) phi0 = phi0) (η : Alt 3) :
    pullAlt (U : E7 →L[ℝ] E7) (opS η) = opS (pullAlt (U : E7 →L[ℝ] E7) η) := by
  unfold opS
  rw [cfa_pullAlt_add, cfa_pullAlt_add, cfa_pullAlt_neg, cfa_pullAlt_smul, cfa_pullAlt_smul,
    cfa_pi1_stab U hU, cfa_pi7_stab U hU]

theorem cfa_opT_stab (U : E7 ≃L[ℝ] E7) (hU : pullAlt (U : E7 →L[ℝ] E7) phi0 = phi0) (η : Alt 3) :
    pullAlt (U : E7 →L[ℝ] E7) (opT η) = opT (pullAlt (U : E7 →L[ℝ] E7) η) := by
  unfold opT
  rw [sub_eq_add_neg, sub_eq_add_neg, cfa_pullAlt_add, cfa_pullAlt_neg, cfa_pullAlt_smul,
    cfa_pi1_stab U hU]


theorem cfa_star0_stab (U : E7 ≃L[ℝ] E7) (hU : pullAlt (U : E7 →L[ℝ] E7) phi0 = phi0)
    {k l : ℕ} (hkl : k + l = Module.finrank ℝ E7) (β : Alt k) :
    pullAlt (U : E7 →L[ℝ] E7) (o7.formHodgeStar hkl β) =
      o7.formHodgeStar hkl (pullAlt (U : E7 →L[ℝ] E7) β) := by
  let D : E7 ≃ₗᵢ[ℝ] E7 := { U.toLinearEquiv with norm_map' := norm_apply_of_pullAlt_phi0 U hU }
  have hdet : LinearMap.det (D.toLinearEquiv : E7 →ₗ[ℝ] E7) = 1 := by
    exact det_eq_one U (gram_det U hU)
  have hor : Orientation.map (Fin 7) D.toLinearEquiv o7 = o7 :=
    (Orientation.map_eq_iff_det_pos o7 D.toLinearEquiv (by simp [finrank_E7.out])).2
      (by rw [hdet]; norm_num)
  have := Orientation.formHodgeStar_compContinuousLinearMap (o := o7) D hkl hkl β
  rw [hor] at this
  exact this

/-- Any frame of `A^*φ₀` and the chosen frame differ by a stabiliser element. -/
theorem cfa_frame_rel (A : E7 ≃L[ℝ] E7) :
    ∃ U : E7 ≃L[ℝ] E7, pullAlt (U : E7 →L[ℝ] E7) phi0 = phi0 ∧
      ((frame (pullAlt (A : E7 →L[ℝ] E7) stdPhi) : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) =
        (U : E7 →L[ℝ] E7).comp (A : E7 →L[ℝ] E7) := by
  have hB := frame_spec (show IsPositive (pullAlt (A : E7 →L[ℝ] E7) stdPhi) from ⟨A, rfl⟩)
  set F := frame (pullAlt (A : E7 →L[ℝ] E7) stdPhi) with hF
  rw [stdPhi_eq_phi0] at hB
  refine ⟨A.symm.trans F, pullAlt_phi0_trans_symm hB, ?_⟩
  ext v; simp

theorem cfa_stab_symm (U : E7 ≃L[ℝ] E7) (hU : pullAlt (U : E7 →L[ℝ] E7) phi0 = phi0) :
    pullAlt ((U.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) phi0 = phi0 := by
  have := congrArg (pullAlt ((U.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)) hU
  rw [pullAlt_symm_pullAlt] at this
  exact this.symm

theorem cfa_frame_symm (A : E7 ≃L[ℝ] E7) (U : E7 ≃L[ℝ] E7)
    (hF : ((frame (pullAlt (A : E7 →L[ℝ] E7) stdPhi) : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) =
        (U : E7 →L[ℝ] E7).comp (A : E7 →L[ℝ] E7)) :
    (((frame (pullAlt (A : E7 →L[ℝ] E7) stdPhi)).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) =
      (A.symm : E7 →L[ℝ] E7).comp (U.symm : E7 →L[ℝ] E7) := by
  refine ContinuousLinearMap.ext fun y => ?_
  have h1 := congrArg (fun L : E7 →L[ℝ] E7 => L (A.symm (U.symm y))) hF
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.apply_symm_apply] at h1
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.comp_apply]
  rw [ContinuousLinearEquiv.symm_apply_eq]; exact h1.symm

/-- Frame independence of a transported operator `A^*(L (A⁻¹)^* x)`. -/
theorem cfa_tr_eq {k l : ℕ} (L : Alt k → Alt l)
    (hL : ∀ U : E7 ≃L[ℝ] E7, pullAlt (U : E7 →L[ℝ] E7) phi0 = phi0 → ∀ x,
      pullAlt (U : E7 →L[ℝ] E7) (L x) = L (pullAlt (U : E7 →L[ℝ] E7) x))
    (A : E7 ≃L[ℝ] E7) (x : Alt k) :
    pullAlt ((frame (pullAlt (A : E7 →L[ℝ] E7) stdPhi) : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
      (L (pullAlt (((frame (pullAlt (A : E7 →L[ℝ] E7) stdPhi)).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) x)) =
      pullAlt (A : E7 →L[ℝ] E7) (L (pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) x)) := by
  obtain ⟨U, hU, hF⟩ := cfa_frame_rel A
  rw [cfa_frame_symm A U hF, hF, pullAlt_comp, pullAlt_comp]
  congr 1
  rw [hL U hU, pullAlt_pullAlt_symm]

/-- Frame independence of a transported inner product. -/
theorem cfa_in_eq {k : ℕ} (I : Alt k → Alt k → ℝ)
    (hI : ∀ U : E7 ≃L[ℝ] E7, pullAlt (U : E7 →L[ℝ] E7) phi0 = phi0 → ∀ x y,
      I (pullAlt (U : E7 →L[ℝ] E7) x) (pullAlt (U : E7 →L[ℝ] E7) y) = I x y)
    (A : E7 ≃L[ℝ] E7) (x y : Alt k) :
    I (pullAlt (((frame (pullAlt (A : E7 →L[ℝ] E7) stdPhi)).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) x)
      (pullAlt (((frame (pullAlt (A : E7 →L[ℝ] E7) stdPhi)).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) y) =
    I (pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) x)
      (pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) y) := by
  obtain ⟨U, hU, hF⟩ := cfa_frame_rel A
  rw [cfa_frame_symm A U hF, pullAlt_comp, pullAlt_comp]
  exact hI U.symm (cfa_stab_symm U hU) _ _

end Existence
end EinsteinSmallDiameter
