import EinsteinSmallDiameter.Existence.SymbolBridgeAux6
import EinsteinSmallDiameter.Existence.SymbolBridgeAux4
import EinsteinSmallDiameter.Existence.SymbolBridgeAux5
import EinsteinSmallDiameter.Existence.ChartSystemSymbolAux2
import EinsteinSmallDiameter.Existence.CoreFrameAux
import EinsteinSmallDiameter.Existence.GaugeOperatorsAux3

/-!
# Symbol bridge: the Lean operator at `φ₀` in increasing coefficients

At `φ₀ = stdPhi`: `starφ`, `opSφ`, `opTφ`, `inner2φ` are the standard ones (the frame of `φ₀` lies in
the stabiliser of `φ₀`), and the three components of `csymPhi0 stdPhi ((coord j).smulRight ζ)`
(= `symDT stdPhi j ζ`) have the coefficients of the integer model of `SymbolBridgeAux2.lean`.
-/

open scoped RealInnerProductSpace
open Module exteriorPower TauCeti

namespace EinsteinSmallDiameter
namespace Existence
open G2 E7

/-! ### `φ₀` as a frame-fixed standard structure -/

theorem sb_isPos : IsPositive stdPhi :=
  ⟨ContinuousLinearEquiv.refl ℝ E7, by simp⟩

/-- The chosen frame of `φ₀` fixes `φ₀`. -/
theorem sb_frame_fix : pullAlt ((frame stdPhi : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) phi0 = phi0 := by
  have h := frame_spec sb_isPos
  calc pullAlt ((frame stdPhi : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) phi0
      = pullAlt ((frame stdPhi : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) stdPhi := by rw [stdPhi_eq_phi0]
    _ = stdPhi := h.symm
    _ = phi0 := stdPhi_eq_phi0

theorem sb_frame_symm_fix :
    pullAlt (((frame stdPhi).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) phi0 = phi0 := by
  conv_lhs => rw [← sb_frame_fix]
  exact pullAlt_symm_pullAlt _ _

/-- `∗_{φ₀}` is the standard star. -/
theorem sb_starφ {k l : ℕ} (hkl : k + l = Module.finrank ℝ E7) (β : Alt k) :
    starφ stdPhi hkl β = o7.formHodgeStar hkl β := by
  unfold starφ
  rw [cfa_star0_stab _ sb_frame_fix, pullAlt_pullAlt_symm]

theorem sb_opTφ (η : Alt 3) : opTφ stdPhi η = opT η := by
  unfold opTφ transport3
  rw [cfa_opT_stab _ sb_frame_fix, pullAlt_pullAlt_symm]

theorem sb_opSφ (η : Alt 3) : opSφ stdPhi η = opS η := by
  unfold opSφ transport3
  rw [cfa_opS_stab _ sb_frame_fix, pullAlt_pullAlt_symm]

theorem sb_inner2φ (α β : Alt 2) : inner2φ stdPhi α β = altInner2 α β := by
  unfold inner2φ
  exact csym_altInner2_pullAlt_of_isometry (frame stdPhi).symm
    (norm_apply_of_pullAlt_phi0 _ sb_frame_symm_fix) α β

theorem sb_inner3φ (α β : Alt 3) : inner3φ stdPhi α β = altInner3 α β := by
  unfold inner3φ
  exact altInner3_pullAlt_of_isometry (frame stdPhi).symm
    (norm_apply_of_pullAlt_phi0 _ sb_frame_symm_fix) α β


/-! ### coefficients of `𝖲`, `𝖳` -/

theorem sb_vec3 (a : Fin 3 → Fin 7) : (fun i : Fin 3 => e (a i)) = ![e (a 0), e (a 1), e (a 2)] := by
  funext i; fin_cases i <;> rfl

theorem sb_inner_phi (ζ : Alt 3) :
    altInner3 ζ phi0 = ∑ k, ζ (fun i => e (sbIdx3.t k i)) * (sbPhi k : ℝ) := by
  rw [altInner3_eq_formInner, sbIdx3.inner_sb]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sb_vec3, phi0_e]; rfl

theorem sb_inner_psi (ζ : Alt 3) (m : Fin 7) :
    altInner3 ζ (iotaPsi m) = ∑ k, ζ (fun i => e (sbIdx3.t k i)) * (sbPsi m k : ℝ) := by
  rw [altInner3_eq_formInner, sbIdx3.inner_sb]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sb_vec3, iotaPsi_e]; rfl

/-- Coefficients of `𝖲`: `(𝖲ζ)_n = ∑ₖ (6𝖲)ₙₖ ζₖ / 6`. -/
theorem sb_opS_coef (ζ : Alt 3) (n : Fin 35) :
    opS ζ (fun i => e (sbIdx3.t n i)) =
      ∑ k, (sbS n k : ℝ) / 6 * ζ (fun i => e (sbIdx3.t k i)) := by
  rw [sb_vec3, opS_apply_e, ← sb_vec3, sb_inner_phi]
  simp only [sb_inner_psi]
  exact sb_opS_alg (fun k => ζ (fun i => e (sbIdx3.t k i))) n

/-- Coefficients of `𝖳`: `(𝖳ζ)_n = ∑ₖ (9𝖳)ₙₖ ζₖ / 9`. -/
theorem sb_opT_coef (ζ : Alt 3) (n : Fin 35) :
    opT ζ (fun i => e (sbIdx3.t n i)) =
      ∑ k, (sbT9 n k : ℝ) / 9 * ζ (fun i => e (sbIdx3.t k i)) := by
  have h : phi0 (fun i => e (sbIdx3.t n i)) = (sbPhi n : ℝ) := by rw [sb_vec3, phi0_e]; rfl
  unfold opT pi1
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul, h]
  rw [sb_inner_phi]
  exact sb_opT_alg (fun k => ζ (fun i => e (sbIdx3.t k i))) n

/-! ### the three blocks -/

/-- `d`-block. -/
theorem sb_block1 (j : Fin 7) (ζ : Alt 3) (m : Fin 35) :
    csymAlt3 ((E7.coord j).smulRight ζ) (fun i => e (sbIdx4.t m i)) =
      ∑ k, (sbM1 j m k : ℝ) * ζ (fun i => e (sbIdx3.t k i)) := by
  show ContinuousAlternatingMap.alternatizeUncurryFin _ _ = _
  rw [sbIdx3.dAlt_sub sbIdx4 sbSub34 sbSub34_spec j ζ m]
  have h := sb_sparse1 (fun r : Fin 4 => sbIdx4.t m r = j) (fun r => (-1) ^ (r : ℕ))
    (sbSub34 m) (fun k => ζ (fun i => e (sbIdx3.t k i)))
  simp only [Int.cast_pow, Int.cast_neg, Int.cast_one] at h
  exact h

/-- `(DΘ ζ)(e_{t₄ m})`. -/
theorem sb_gamma (ζ : Alt 3) (m : Fin 35) :
    csymTh stdPhi ζ (fun i => e (sbIdx4.t m i)) =
      ∑ k, (sbQS m k : ℝ) / 6 * ζ (fun i => e (sbIdx3.t k i)) := by
  rw [csymTh_apply, fderiv_Theta_eq_star_opS sb_isPos, sb_starφ, sb_opSφ]
  rw [sbIdx3.star_sg sbIdx4 (rfl : 3 + 4 = 7) (opS ζ) m]
  simp only [sb_opS_coef]
  exact sb_lin (fun n => sbSg34 n m) sbS 6 _

/-- `(∗₀𝖳 ζ)(e_{t₄ m})`. -/
theorem sb_delta (ζ : Alt 3) (m : Fin 35) :
    csymS1 stdPhi ζ (fun i => e (sbIdx4.t m i)) =
      ∑ k, (sbQT m k : ℝ) / 9 * ζ (fun i => e (sbIdx3.t k i)) := by
  rw [csymS1_apply, sb_starφ, sb_opTφ]
  rw [sbIdx3.star_sg sbIdx4 (rfl : 3 + 4 = 7) (opT ζ) m]
  simp only [sb_opT_coef]
  exact sb_lin (fun n => sbSg34 n m) sbT9 9 _

/-- `d(DΘ)`-block. -/
theorem sb_block2 (j : Fin 7) (ζ : Alt 3) (p : Fin 21) :
    csymAlt4 ((csymTh stdPhi).comp ((E7.coord j).smulRight ζ)) (fun i => e (sbIdx5.t p i)) =
      ∑ k, (sbM2 j p k : ℝ) / 6 * ζ (fun i => e (sbIdx3.t k i)) := by
  have hZ : (csymTh stdPhi).comp ((E7.coord j).smulRight ζ) =
      (E7.coord j).smulRight (csymTh stdPhi ζ) := by
    ext v; simp
  rw [hZ]
  show ContinuousAlternatingMap.alternatizeUncurryFin _ _ = _
  rw [sbIdx4.dAlt_sub sbIdx5 sbSub45 sbSub45_spec j _ p]
  simp only [sb_gamma]
  have h := sb_sparse2 (fun r : Fin 5 => sbIdx5.t p r = j) (fun r => (-1) ^ (r : ℕ))
    (sbSub45 p) sbQS 6 (fun k => ζ (fun i => e (sbIdx3.t k i)))
  simp only [Int.cast_pow, Int.cast_neg, Int.cast_one] at h
  exact h

/-- `D5` coefficients (unmemoised `sbD5q`). -/
theorem sb_D5 (j : Fin 7) (ζ : Alt 3) (p : Fin 21) :
    csymAlt4 ((csymS1 stdPhi).comp ((E7.coord j).smulRight ζ)) (fun i => e (sbIdx5.t p i)) =
      ∑ k, (sbD5q j p k : ℝ) / 9 * ζ (fun i => e (sbIdx3.t k i)) := by
  have hZ : (csymS1 stdPhi).comp ((E7.coord j).smulRight ζ) =
      (E7.coord j).smulRight (csymS1 stdPhi ζ) := by
    ext v; simp
  rw [hZ]
  show ContinuousAlternatingMap.alternatizeUncurryFin _ _ = _
  rw [sbIdx4.dAlt_sub sbIdx5 sbSub45 sbSub45_spec j _ p]
  simp only [sb_delta]
  have h := sb_sparse2 (fun r : Fin 5 => sbIdx5.t p r = j) (fun r => (-1) ^ (r : ℕ))
    (sbSub45 p) sbQT 9 (fun k => ζ (fun i => e (sbIdx3.t k i)))
  simp only [Int.cast_pow, Int.cast_neg, Int.cast_one] at h
  exact h

theorem sb_curry_phi (i : Fin 7) (a : Fin 21) :
    (stdPhi.curryLeft (E7.e i)) (fun r => e (sbIdx2.t a r)) = (sbPhi2 i a : ℝ) := by
  rw [stdPhi_eq_phi0, ContinuousAlternatingMap.curryLeft_apply_apply]
  have : (Matrix.vecCons (E7.e i) (fun r : Fin 2 => e (sbIdx2.t a r))) =
      ![e i, e (sbIdx2.t a 0), e (sbIdx2.t a 1)] := by
    funext r; fin_cases r <;> rfl
  rw [this, phi0_e]; rfl

theorem sb_star52 (ω : Alt 5) (a : Fin 21) :
    o7.formHodgeStar (deg7 (rfl : 5 + 2 = 7)) ω (fun i => e (sbIdx2.t a i)) =
      ∑ p, (sbSg52 p a : ℝ) * ω (fun i => e (sbIdx5.t p i)) :=
  sbIdx5.star_sg sbIdx2 (rfl : 5 + 2 = 7) ω a

/-- gauge-block. -/
theorem sb_block3 (j : Fin 7) (ζ : Alt 3) (i : Fin 7) :
    csymGc stdPhi (csymAlt4 ((csymS1 stdPhi).comp ((E7.coord j).smulRight ζ))) 0 0 i =
      ∑ k, (sbM3 j i k : ℝ) / 9 * ζ (fun i => e (sbIdx3.t k i)) := by
  unfold csymGc
  rw [sb_inner2φ, csym_inner3_zero_right, add_zero, csym_altInner2_eq_formInner, sbIdx2.inner_sb]
  have hst : ∀ a : Fin 21, (-(csymS2 stdPhi (csymAlt4 ((csymS1 stdPhi).comp ((E7.coord j).smulRight ζ)))))
      (fun r => e (sbIdx2.t a r)) =
      -∑ k, ((∑ p, sbSg52d p a * sbD5 j p k : ℤ) : ℝ) / 9 * ζ (fun i => e (sbIdx3.t k i)) := by
    intro a
    rw [ContinuousAlternatingMap.neg_apply, csymS2_apply, sb_starφ, sb_star52]
    simp only [sb_D5, sbSg52_eq, ← sbD5_eq]
    rw [sb_lin (fun p => sbSg52d p a) (sbD5 j) 9 _]
  simp only [hst, sb_curry_phi, sbphi2_eq]
  have h := sb_lin (fun a => -sbPhi2d i a) (fun a k => ∑ p, sbSg52d p a * sbD5 j p k) 9
    (fun k => ζ (fun i => e (sbIdx3.t k i)))
  have h2 : ∀ a : Fin 21, (sbPhi2d i a : ℝ) * -(∑ k, ((∑ p, sbSg52d p a * sbD5 j p k : ℤ) : ℝ) / 9 *
      ζ (fun i => e (sbIdx3.t k i))) = ((-sbPhi2d i a : ℤ) : ℝ) * ∑ k, ((∑ p, sbSg52d p a * sbD5 j p k : ℤ) : ℝ) / 9 *
      ζ (fun i => e (sbIdx3.t k i)) := by
    intro a; push_cast; ring
  simp only [h2]
  exact h

end Existence
end EinsteinSmallDiameter
