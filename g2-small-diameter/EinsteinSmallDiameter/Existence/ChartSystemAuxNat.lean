import EinsteinSmallDiameter.Existence.GaugeOperators
import EinsteinSmallDiameter.Existence.PackageFieldsAux
import EinsteinSmallDiameter.Existence.GaugeOperators
import EinsteinSmallDiameter.Existence.PackageFieldsAux

/-!
# Helpers of `ChartSystem.lean`: pointwise `GL(7)`-equivariance of `∗_w`, `𝖳_w`, `⟨,⟩_w`

For a positive `w` and any linear automorphism `S` of `ℝ⁷`: `∗_{S^*w}(S^*β) = S^*(∗_w β)`,
`𝖳_{S^*w}(S^*η) = S^*(𝖳_w η)`, `⟨S^*α, S^*β⟩_{S^*w} = ⟨α, β⟩_w` (`csn_starφ_pullAlt`,
`csn_opTφ_pullAlt`, `csn_inner2φ_pullAlt`, `csn_inner3φ_pullAlt`). The key is frame independence:
two frames of `w` differ by an element of the stabiliser of `φ₀`, which is an isometry of
determinant one, so it commutes with the Hodge star and preserves the inner products.
-/

open scoped ContDiff Manifold NNReal ENNReal
namespace EinsteinSmallDiameter
namespace Existence
open G2

theorem csn_star0_stab (U : E7 ≃L[ℝ] E7) (hU : pullAlt (U : E7 →L[ℝ] E7) phi0 = phi0)
    {k l : ℕ} (hkl : k + l = Module.finrank ℝ E7) (β : Alt k) :
    pullAlt (U : E7 →L[ℝ] E7) (o7.formHodgeStar hkl β) =
      o7.formHodgeStar hkl (pullAlt (U : E7 →L[ℝ] E7) β) := by
  let D : E7 ≃ₗᵢ[ℝ] E7 := { U.toLinearEquiv with norm_map' := norm_apply_of_pullAlt_phi0 U hU }
  have hdet : LinearMap.det (D.toLinearEquiv : E7 →ₗ[ℝ] E7) = 1 := by
    exact det_eq_one U (gram_det U hU)
  have hor : Orientation.map (Fin 7) D.toLinearEquiv o7 = o7 :=
    (Orientation.map_eq_iff_det_pos o7 D.toLinearEquiv (by simp [finrank_E7.out])).2 (by rw [hdet]; norm_num)
  have := Orientation.formHodgeStar_compContinuousLinearMap (o := o7) D hkl hkl β
  rw [hor] at this
  exact this

/-- `pullAlt (c • B) = c^k • pullAlt B`. -/
theorem csn_pullAlt_smul {k : ℕ} (c : ℝ) (B : E7 →L[ℝ] E7) (w : Alt k) :
    pullAlt (c • B) w = c ^ k • pullAlt B w := by
  ext v
  simp only [pullAlt_apply, ContinuousAlternatingMap.smul_apply]
  have := w.toMultilinearMap.map_smul_univ (fun _ => c) (fun i => B (v i))
  simpa [smul_eq_mul, Finset.prod_const] using this

/-- the inverse of a stabiliser element is one. -/
theorem csn_stab_symm (U : E7 ≃L[ℝ] E7) (hU : pullAlt (U : E7 →L[ℝ] E7) phi0 = phi0) :
    pullAlt ((U.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) phi0 = phi0 := by
  have := congrArg (pullAlt ((U.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)) hU
  rw [pullAlt_symm_pullAlt] at this
  exact this.symm

/-- Frame relation: any frame `A` of `w = A^*φ₀` and the chosen frame differ by a stabiliser element. -/
theorem csn_frame_rel (A : E7 ≃L[ℝ] E7) :
    ∃ U : E7 ≃L[ℝ] E7, pullAlt (U : E7 →L[ℝ] E7) phi0 = phi0 ∧
      ((frame (pullAlt (A : E7 →L[ℝ] E7) stdPhi) : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) =
        (U : E7 →L[ℝ] E7).comp (A : E7 →L[ℝ] E7) := by
  have hB := frame_spec (show IsPositive (pullAlt (A : E7 →L[ℝ] E7) stdPhi) from ⟨A, rfl⟩)
  set F := frame (pullAlt (A : E7 →L[ℝ] E7) stdPhi) with hF
  rw [stdPhi_eq_phi0] at hB
  refine ⟨A.symm.trans F, pullAlt_phi0_trans_symm hB, ?_⟩
  ext v; simp

/-- the transport of a pointwise operator by the frame of `w`. -/
noncomputable def csnTr (w : Alt 3) {k l : ℕ} (L : Alt k → Alt l) (x : Alt k) : Alt l :=
  pullAlt ((frame w : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
    (L (pullAlt (((frame w).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) x))

theorem csn_tr_eq {k l : ℕ} (L : Alt k → Alt l)
    (hL : ∀ U : E7 ≃L[ℝ] E7, pullAlt (U : E7 →L[ℝ] E7) phi0 = phi0 → ∀ x,
      pullAlt (U : E7 →L[ℝ] E7) (L x) = L (pullAlt (U : E7 →L[ℝ] E7) x))
    (A : E7 ≃L[ℝ] E7) (x : Alt k) :
    csnTr (pullAlt (A : E7 →L[ℝ] E7) stdPhi) L x =
      pullAlt (A : E7 →L[ℝ] E7) (L (pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) x)) := by
  obtain ⟨U, hU, hF⟩ := csn_frame_rel A
  have hFs : (((frame (pullAlt (A : E7 →L[ℝ] E7) stdPhi)).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) =
      (A.symm : E7 →L[ℝ] E7).comp (U.symm : E7 →L[ℝ] E7) := by
    refine ContinuousLinearMap.ext fun y => ?_
    have h1 := congrArg (fun L : E7 →L[ℝ] E7 => L (A.symm (U.symm y))) hF
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.apply_symm_apply] at h1
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.comp_apply]
    rw [ContinuousLinearEquiv.symm_apply_eq]; exact h1.symm
  unfold csnTr
  rw [hFs, hF, pullAlt_comp, pullAlt_comp]
  congr 1
  rw [hL U hU, pullAlt_pullAlt_symm]


/-- Isometry invariance of the library inner product of `k`-forms. -/
theorem csn_formInner_pullAlt {k : ℕ} (A : E7 ≃L[ℝ] E7) (hA : ∀ v, ‖A v‖ = ‖v‖) (η ζ : Alt k) :
    TauCeti.alternatingFormInner E7 k (pullAlt (A : E7 →L[ℝ] E7) η) (pullAlt (A : E7 →L[ℝ] E7) ζ) =
      TauCeti.alternatingFormInner E7 k η ζ := by
  let L : E7 ≃ₗᵢ[ℝ] E7 := { A.toLinearEquiv with norm_map' := hA }
  rw [TauCeti.alternatingFormInner_eq_sum eb, TauCeti.alternatingFormInner_eq_sum (eb.map L)]
  refine Finset.sum_congr rfl fun s _ => ?_
  have : (eb.map L : Fin 7 → E7) ∘ Set.powersetCard.ofFinEmbEquiv.symm s =
    (A : E7 →L[ℝ] E7) ∘ (eb ∘ Set.powersetCard.ofFinEmbEquiv.symm s) := by
    funext i; simp [L]
  rw [this]
  rfl

theorem csn_altInner2_eq (α β : Alt 2) : altInner2 α β = TauCeti.alternatingFormInner E7 2 α β := by
  rw [inner_expand, sum_pi_two]
  unfold altInner2
  simp only [ecoef, Nat.factorial]
  norm_num
  have hf : ∀ i j : Fin 7, (fun i_1 => E7.e (![i, j] i_1)) = ![E7.e i, E7.e j] := by
    intro i j; funext x; fin_cases x <;> rfl
  simp only [hf]

theorem csn_altInner2_pullAlt (A : E7 ≃L[ℝ] E7) (hA : ∀ v, ‖A v‖ = ‖v‖) (α β : Alt 2) :
    altInner2 (pullAlt (A : E7 →L[ℝ] E7) α) (pullAlt (A : E7 →L[ℝ] E7) β) = altInner2 α β := by
  rw [csn_altInner2_eq, csn_altInner2_eq]; exact csn_formInner_pullAlt A hA α β

/-- the inner product transported by the frame of `w`. -/
noncomputable def csnIn (w : Alt 3) {k : ℕ} (I : Alt k → Alt k → ℝ) (x y : Alt k) : ℝ :=
  I (pullAlt (((frame w).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) x)
    (pullAlt (((frame w).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) y)

theorem csn_in_eq {k : ℕ} (I : Alt k → Alt k → ℝ)
    (hI : ∀ U : E7 ≃L[ℝ] E7, pullAlt (U : E7 →L[ℝ] E7) phi0 = phi0 → ∀ x y,
      I (pullAlt (U : E7 →L[ℝ] E7) x) (pullAlt (U : E7 →L[ℝ] E7) y) = I x y)
    (A : E7 ≃L[ℝ] E7) (x y : Alt k) :
    csnIn (pullAlt (A : E7 →L[ℝ] E7) stdPhi) I x y =
      I (pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) x)
        (pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) y) := by
  obtain ⟨U, hU, hF⟩ := csn_frame_rel A
  have hFs : (((frame (pullAlt (A : E7 →L[ℝ] E7) stdPhi)).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) =
      (A.symm : E7 →L[ℝ] E7).comp (U.symm : E7 →L[ℝ] E7) := by
    refine ContinuousLinearMap.ext fun y => ?_
    have h1 := congrArg (fun L : E7 →L[ℝ] E7 => L (A.symm (U.symm y))) hF
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.apply_symm_apply] at h1
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.comp_apply]
    rw [ContinuousLinearEquiv.symm_apply_eq]; exact h1.symm
  unfold csnIn
  rw [hFs, pullAlt_comp, pullAlt_comp]
  exact hI U.symm (csn_stab_symm U hU) _ _

/-- Scaling combined with a linear isomorphism: `x ↦ B (c x)`. -/
noncomputable def csnSc (B : E7 ≃L[ℝ] E7) {c : ℝ} (hc : c ≠ 0) : E7 ≃L[ℝ] E7 :=
  (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)).trans B

theorem csn_pullAlt_Sc {k : ℕ} (B : E7 ≃L[ℝ] E7) {c : ℝ} (hc : c ≠ 0) (x : Alt k) :
    pullAlt ((csnSc B hc : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) x = c ^ k • pullAlt (B : E7 →L[ℝ] E7) x := by
  have h1 : ((csnSc B hc : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) =
      (B : E7 →L[ℝ] E7).comp (c • ContinuousLinearMap.id ℝ E7) := by
    ext v; simp [csnSc]
  rw [h1, pullAlt_comp, csn_pullAlt_smul, pullAlt_id]

theorem csn_tr_pullAlt {k l : ℕ} (L : Alt k → Alt l)
    (hL : ∀ U : E7 ≃L[ℝ] E7, pullAlt (U : E7 →L[ℝ] E7) phi0 = phi0 → ∀ x,
      pullAlt (U : E7 →L[ℝ] E7) (L x) = L (pullAlt (U : E7 →L[ℝ] E7) x))
    {w : Alt 3} (hw : IsPositive w) (S : E7 ≃L[ℝ] E7) (x : Alt k) :
    csnTr (pullAlt (S : E7 →L[ℝ] E7) w) L (pullAlt (S : E7 →L[ℝ] E7) x) =
      pullAlt (S : E7 →L[ℝ] E7) (csnTr w L x) := by
  obtain ⟨A, rfl⟩ := hw
  have h1 : pullAlt (S : E7 →L[ℝ] E7) (pullAlt (A : E7 →L[ℝ] E7) stdPhi) =
      pullAlt ((S.trans A : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) stdPhi := by
    rw [← pullAlt_comp]; rfl
  rw [h1, csn_tr_eq L hL, csn_tr_eq L hL]
  have h2 : pullAlt (((S.trans A).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (pullAlt (S : E7 →L[ℝ] E7) x) =
      pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) x := by
    have : ((((S.trans A).symm : E7 ≃L[ℝ] E7)) : E7 →L[ℝ] E7) =
        (S.symm : E7 →L[ℝ] E7).comp (A.symm : E7 →L[ℝ] E7) := by ext v; simp
    rw [this, pullAlt_comp, pullAlt_symm_pullAlt]
  rw [h2]
  have : ((S.trans A : E7 ≃L[ℝ] E7)  : E7 →L[ℝ] E7) = (A : E7 →L[ℝ] E7).comp (S : E7 →L[ℝ] E7) := by
    ext v; simp
  rw [this, pullAlt_comp]

theorem csn_in_pullAlt {k : ℕ} (I : Alt k → Alt k → ℝ)
    (hI : ∀ U : E7 ≃L[ℝ] E7, pullAlt (U : E7 →L[ℝ] E7) phi0 = phi0 → ∀ x y,
      I (pullAlt (U : E7 →L[ℝ] E7) x) (pullAlt (U : E7 →L[ℝ] E7) y) = I x y)
    {w : Alt 3} (hw : IsPositive w) (S : E7 ≃L[ℝ] E7) (x y : Alt k) :
    csnIn (pullAlt (S : E7 →L[ℝ] E7) w) I (pullAlt (S : E7 →L[ℝ] E7) x) (pullAlt (S : E7 →L[ℝ] E7) y) =
      csnIn w I x y := by
  obtain ⟨A, rfl⟩ := hw
  have h1 : pullAlt (S : E7 →L[ℝ] E7) (pullAlt (A : E7 →L[ℝ] E7) stdPhi) =
      pullAlt ((S.trans A : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) stdPhi := by
    rw [← pullAlt_comp]; rfl
  rw [h1, csn_in_eq I hI, csn_in_eq I hI]
  have h2 : ∀ z : Alt k, pullAlt (((S.trans A).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (pullAlt (S : E7 →L[ℝ] E7) z) =
      pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) z := by
    intro z
    have : ((((S.trans A).symm : E7 ≃L[ℝ] E7)) : E7 →L[ℝ] E7) =
        (S.symm : E7 →L[ℝ] E7).comp (A.symm : E7 →L[ℝ] E7) := by ext v; simp
    rw [this, pullAlt_comp, pullAlt_symm_pullAlt]
  rw [h2, h2]

/-! Instances: star, `𝖳`, inner products. -/

theorem csn_opT_stab (U : E7 ≃L[ℝ] E7) (hU : pullAlt (U : E7 →L[ℝ] E7) phi0 = phi0) (x : Alt 3) :
    pullAlt (U : E7 →L[ℝ] E7) (opT x) = opT (pullAlt (U : E7 →L[ℝ] E7) x) := by
  unfold opT
  rw [pullAlt_sub, pi1_pullAlt U (norm_apply_of_pullAlt_phi0 U hU) hU]
  congr 1

theorem csn_altInner3_stab (U : E7 ≃L[ℝ] E7) (hU : pullAlt (U : E7 →L[ℝ] E7) phi0 = phi0) (x y : Alt 3) :
    altInner3 (pullAlt (U : E7 →L[ℝ] E7) x) (pullAlt (U : E7 →L[ℝ] E7) y) = altInner3 x y :=
  altInner3_pullAlt_of_isometry U (norm_apply_of_pullAlt_phi0 U hU) x y

theorem csn_altInner2_stab (U : E7 ≃L[ℝ] E7) (hU : pullAlt (U : E7 →L[ℝ] E7) phi0 = phi0) (x y : Alt 2) :
    altInner2 (pullAlt (U : E7 →L[ℝ] E7) x) (pullAlt (U : E7 →L[ℝ] E7) y) = altInner2 x y :=
  csn_altInner2_pullAlt U (norm_apply_of_pullAlt_phi0 U hU) x y

theorem csn_starφ_pullAlt {w : Alt 3} (hw : IsPositive w) (S : E7 ≃L[ℝ] E7) {k l : ℕ}
    (hkl : k + l = Module.finrank ℝ E7) (β : Alt k) :
    starφ (pullAlt (S : E7 →L[ℝ] E7) w) hkl (pullAlt (S : E7 →L[ℝ] E7) β) =
      pullAlt (S : E7 →L[ℝ] E7) (starφ w hkl β) :=
  csn_tr_pullAlt (o7.formHodgeStar hkl) (fun U hU x => csn_star0_stab U hU hkl x) hw S β

theorem csn_opTφ_pullAlt {w : Alt 3} (hw : IsPositive w) (S : E7 ≃L[ℝ] E7) (η : Alt 3) :
    opTφ (pullAlt (S : E7 →L[ℝ] E7) w) (pullAlt (S : E7 →L[ℝ] E7) η) =
      pullAlt (S : E7 →L[ℝ] E7) (opTφ w η) :=
  csn_tr_pullAlt opT (fun U hU x => csn_opT_stab U hU x) hw S η

theorem csn_inner2φ_pullAlt {w : Alt 3} (hw : IsPositive w) (S : E7 ≃L[ℝ] E7) (α β : Alt 2) :
    inner2φ (pullAlt (S : E7 →L[ℝ] E7) w) (pullAlt (S : E7 →L[ℝ] E7) α) (pullAlt (S : E7 →L[ℝ] E7) β) =
      inner2φ w α β :=
  csn_in_pullAlt altInner2 (fun U hU x y => csn_altInner2_stab U hU x y) hw S α β

theorem csn_inner3φ_pullAlt {w : Alt 3} (hw : IsPositive w) (S : E7 ≃L[ℝ] E7) (α β : Alt 3) :
    inner3φ (pullAlt (S : E7 →L[ℝ] E7) w) (pullAlt (S : E7 →L[ℝ] E7) α) (pullAlt (S : E7 →L[ℝ] E7) β) =
      inner3φ w α β :=
  csn_in_pullAlt altInner3 (fun U hU x y => csn_altInner3_stab U hU x y) hw S α β

end Existence
end EinsteinSmallDiameter
