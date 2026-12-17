import EinsteinSmallDiameter.Approx.BetaBound14
import EinsteinSmallDiameter.Approx.GlocBound2
import EinsteinSmallDiameter.Approx.CurvatureClosedAux1

/-!
# JC2a, part 2: the local formula for `G_σ` in the array coordinates (other families)

For `w ∈ E6` at positive distance from all planes of `σ`, there are a lattice point `mn0` and a neighbourhood `N ∋ w`
on which every frame component of `G_σ` is an explicit function of the array coordinates `X = X_{mn0}(y)` alone:
`G_σ(E_a, E_b)(y) = PhiAB P mn0 a b (X)`, where
`PhiAB = Rform − (⋆_⊥ d σloc)(E_a,E_b)`, with
* `Rform = 2m̃ Hb(x(X)) (e^{13} − e^{24})(E_a,E_b) + blkMain + blkTail` (`Rc_caseA`),
* `σloc(X) = Hb(x(X)) + Tarr(X)`, `x(X) = λ_{mn0} + (X¹,X²)/(2L₂)` (the local form of `h_σ`, `gσ_eq_local`),
* `(dσ_k)(X) = Dσloc(X)(wArr_k X)` (`fderiv_Xarr_frame`).
When no lattice point is within `3/8` of the base point (case B), `mn0` is the nearest lattice point and
`Tarr(X) = 0`, `blkMain = blkTail = 0` automatically (not needed here).
-/

open scoped ContDiff Manifold
open Filter

namespace EinsteinSmallDiameter
namespace Approx
namespace GaugeExtX
namespace CoefAux2a

open Construction Nil Curv Curv.CM Curv.CD Curv.CS
open EinsteinSmallDiameter.Approx.BulkTorsion

/-- The base point `x(X) = λ_{mn0} + (X¹, X²)/(2L₂)` in terms of the array coordinates. -/
noncomputable def xOf (P : Params) (mn0 : ℤ × ℤ) (X : Assembly.Potentials.E3) : Assembly.Potentials.E2 :=
  latPt mn0 + (1 / (2 * P.L2)) • ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![X 0, X 1])

theorem baseUnit_eq_xOf (P : Params) (h23 : P.L2 = P.L3) (mn0 : ℤ × ℤ) (y : H) :
    baseUnit P y = xOf P mn0 (Xarr P (2 * mn0.1) (2 * mn0.2) y) := by
  have hL2 := P.L2_pos
  ext i
  fin_cases i
  · simp [xOf, baseUnit, latPt, fa_Xarr0]
    field_simp
    ring
  · simp [xOf, baseUnit, latPt, fa_Xarr1]
    rw [← h23]
    field_simp
    ring

theorem contDiff_xOf (P : Params) (mn0 : ℤ × ℤ) : ContDiff ℝ ∞ (xOf P mn0) := by
  unfold xOf
  refine contDiff_const.add (ContDiff.const_smul _ ?_)
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · simpa using (EuclideanSpace.proj (0 : Fin 3) : Assembly.Potentials.E3 →L[ℝ] ℝ).contDiff
  · simpa using (EuclideanSpace.proj (1 : Fin 3) : Assembly.Potentials.E3 →L[ℝ] ℝ).contDiff

/-- The local form of `h_σ` near the array `mn0` in the array coordinates. -/
noncomputable def sigLoc (P : Params) (mn0 : ℤ × ℤ) (X : Assembly.Potentials.E3) : ℝ :=
  Hb P (xOf P mn0 X) + Tarr P X

/-- `(⋆_⊥-input) dσ_k = Dσloc(X)(wArr_k X)`. -/
noncomputable def dsig (P : Params) (mn0 : ℤ × ℤ) (k : Fin 6) (X : Assembly.Potentials.E3) : ℝ :=
  fderiv ℝ (sigLoc P mn0) X (wArr P k X)

/-- The `Rc`-part of the local formula. -/
noncomputable def Rform (P : Params) (mn0 : ℤ × ℤ) (a b : Fin 6) (X : Assembly.Potentials.E3) : ℝ :=
  2 * Scales.mt P * Hb P (xOf P mn0 X) * (evp 1 3 a b - evp 2 4 a b) + (blkMain P a b X + blkTail P a b X)

/-- **The frame component `(a,b)` of `G_σ` as an explicit function of the array coordinates** (this is the function
`Φ`): `Rform − (⋆_⊥ dσloc)(E_a, E_b)`. -/
noncomputable def PhiAB (P : Params) (mn0 : ℤ × ℤ) (a b : Fin 6) (X : Assembly.Potentials.E3) : ℝ :=
  Rform P mn0 a b X - (dsig P mn0 3 X * evp 4 5 a b + dsig P mn0 4 X * evp 5 3 a b + dsig P mn0 5 X * evp 3 4 a b)

/-- Nearest lattice point. -/
theorem exists_nearest (x : Assembly.Potentials.E2) : ∃ mn : ℤ × ℤ, ‖x - latPt mn‖ < 3 / 4 := by
  refine ⟨(round (x 0), round (x 1)), ?_⟩
  have h0 : |x 0 - round (x 0)| ≤ 1 / 2 := abs_sub_round (x 0)
  have h1 : |x 1 - round (x 1)| ≤ 1 / 2 := abs_sub_round (x 1)
  rw [EuclideanSpace.norm_eq, Real.sqrt_lt' (by norm_num), Fin.sum_univ_two]
  simp only [latPt, Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
  have e0 : (EuclideanSpace.equiv (Fin 2) ℝ).symm ![((round (x 0) : ℤ) : ℝ), ((round (x 1) : ℤ) : ℝ)] 0 =
      (round (x 0) : ℝ) := rfl
  have e1 : (EuclideanSpace.equiv (Fin 2) ℝ).symm ![((round (x 0) : ℤ) : ℝ), ((round (x 1) : ℤ) : ℝ)] 1 =
      (round (x 1) : ℝ) := rfl
  rw [e0, e1]
  have := sq_le_sq' (by linarith [abs_le.1 h0]) (abs_le.1 h0).2
  have := sq_le_sq' (by linarith [abs_le.1 h1]) (abs_le.1 h1).2
  nlinarith [sq_abs (x 0 - round (x 0)), sq_abs (x 1 - round (x 1)), abs_nonneg (x 0 - round (x 0)),
    abs_nonneg (x 1 - round (x 1))]

/-- **The local formula.** At a point `z` of `E6` at positive distance `≥ ρ` from all planes of `σ` there are a lattice
point `mn0` with `‖x(z) − λ_{mn0}‖ < 3/4` and an open neighbourhood `N ∋ z` on which `‖x(w) − λ_{mn0}‖ < 7/8`, the array
coordinates avoid the charges, and every frame component of `G_σ` equals `PhiAB P mn0 a b (X_{mn0}(w))`. -/
theorem gsigma_local (P : Params) (h23 : P.L2 = P.L3) (z : E6) (ρ : ℝ) (hρ : 0 < ρ)
    (hz : ∀ a b c : ℤ, a % 2 = 0 → b % 2 = 0 → c % 2 = 0 →
      ρ ≤ Real.sqrt ((P.L2 * (toE6.symm z).y4 - P.L2 * a) ^ 2 + (P.L3 * (toE6.symm z).y5 - P.L3 * b) ^ 2 +
        (P.LT * ((toE6.symm z).y6 - c - (toE6.symm z).y2 * ((toE6.symm z).y5 - b) -
          (toE6.symm z).y3 * ((toE6.symm z).y4 - a))) ^ 2)) :
    ∃ (mn0 : ℤ × ℤ) (N : Set E6), IsOpen N ∧ z ∈ N ∧
      ‖baseUnit P (toE6.symm z) - latPt mn0‖ < 3 / 4 ∧
      ∀ w ∈ N, ‖baseUnit P (toE6.symm w) - latPt mn0‖ < 7 / 8 ∧
        (∀ j : ℤ, 0 < ‖Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm w) - ((2 * j : ℝ) * P.LT) • Assembly.Potentials.ez‖) ∧
        ∀ a b : Fin 6, Gsigma P (toE6.symm w) ![Xf P a w, Xf P b w] =
          PhiAB P mn0 a b (Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm w)) := by
  have hLT := P.LT_pos
  obtain ⟨hA, hB⟩ := gσ_eq_local P h23 z
  set x0 := baseUnit P (toE6.symm z) with hx0
  let N2 : Set E6 := {w | ‖baseUnit P (toE6.symm w) - x0‖ < 1 / 8}
  have hN2o : IsOpen N2 :=
    isOpen_lt (((contDiff_baseUnit P).continuous.sub continuous_const).norm) continuous_const
  have hzN2 : z ∈ N2 := by simp [N2, hx0]
  -- the choice of `mn0`, a neighbourhood `N1` with the local form of `gσ`, and the vanishing of the other terms
  have key : ∃ (mn0 : ℤ × ℤ) (N1 : Set E6), IsOpen N1 ∧ z ∈ N1 ∧ ‖x0 - latPt mn0‖ < 3 / 4 ∧
      (∀ w ∈ N1 ∩ N2, gσ P w = Hb P (baseUnit P (toE6.symm w)) +
        Tarr P (Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm w))) ∧
      (∀ mn : ℤ × ℤ, mn ≠ mn0 → 3 / 8 ≤ ‖x0 - latPt mn‖) := by
    by_cases hAc : ∃ mn0 : ℤ × ℤ, ‖x0 - latPt mn0‖ < 3 / 8
    · obtain ⟨mn0, hmn0⟩ := hAc
      obtain ⟨N1, hN1o, hzN1, hN1⟩ := hA mn0 hmn0
      refine ⟨mn0, N1, hN1o, hzN1, by linarith, fun w hw => hN1 w hw.1, fun mn hne => ?_⟩
      have := latPt_far mn0 mn hne x0
      linarith
    · push_neg at hAc
      obtain ⟨mn0, hmn0⟩ := exists_nearest x0
      obtain ⟨N1, hN1o, hzN1, hN1⟩ := hB hAc
      refine ⟨mn0, N1, hN1o, hzN1, hmn0, fun w hw => ?_, fun mn _ => hAc mn⟩
      rw [show gσ P w = Hb P (baseUnit P (toE6.symm w)) from hN1 w hw.1]
      have h0 : chiB P mn0 (toE6.symm w) = 0 := chiB_eq_zero_far P h23 mn0 z w (hAc mn0) hw.2
      have : Tarr P (Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm w)) = 0 := by
        unfold Tarr
        have e : cutoff (Assembly.Potentials.rhoAx (Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm w)) / (P.L2 / 4)) = 0 := h0
        rw [e, zero_mul]
      rw [this, add_zero]
  obtain ⟨mn0, N1, hN1o, hzN1, hmn0, hev0, hfarz⟩ := key
  -- charges
  set Vnc : Set E6 := {w | (1 / P.LT) • Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm w) ∉ Assembly.Potentials.charges} with hVnc
  have hVo : IsOpen Vnc := by
    have hc : Continuous (fun w : E6 => (1 / P.LT) • Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm w)) :=
      (continuous_const_smul (1 / P.LT)).comp (contDiff_Xarr P _ _).continuous
    exact (Assembly.Potentials.isClosed_charges.isOpen_compl).preimage hc
  have hdistz : ∀ j : ℤ, 0 < ‖Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm z) - ((2 * j : ℝ) * P.LT) • Assembly.Potentials.ez‖ := by
    intro j
    have h := hz (2 * mn0.1) (2 * mn0.2) (2 * j) (by omega) (by omega) (by omega)
    have e := norm_Xarr_sub P (2 * mn0.1) (2 * mn0.2) (2 * j) (toE6.symm z)
    push_cast at e h
    rw [e]
    exact lt_of_lt_of_le hρ h
  have hzV : z ∈ Vnc := notCharge_of_pos P _ hdistz
  refine ⟨mn0, N1 ∩ N2 ∩ Vnc, (hN1o.inter hN2o).inter hVo, ⟨⟨hzN1, hzN2⟩, hzV⟩, hmn0, fun w hw => ?_⟩
  obtain ⟨⟨hw1, hw2⟩, hwV⟩ := hw
  have hw2' : ‖baseUnit P (toE6.symm w) - x0‖ < 1 / 8 := hw2
  refine ⟨?_, ?_, fun a b => ?_⟩
  · have h1 := norm_sub_le_norm_sub_add_norm_sub (baseUnit P (toE6.symm w)) x0 (latPt mn0)
    linarith
  · intro j
    by_contra hcon
    push_neg at hcon
    have h0 : ‖Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm w) - ((2 * j : ℝ) * P.LT) • Assembly.Potentials.ez‖ = 0 :=
      le_antisymm hcon (norm_nonneg _)
    rw [norm_eq_zero, sub_eq_zero] at h0
    apply hwV
    refine ⟨j, ?_⟩
    rw [h0, smul_smul]
    congr 1
    field_simp
  · set X := Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm w) with hX
    have hnc : (1 / P.LT) • X ∉ Assembly.Potentials.charges := hwV
    have hev : gσ P =ᶠ[nhds (toE6 (toE6.symm w))] fun w' => Hb P (baseUnit P (toE6.symm w')) +
        Tarr P (Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm w')) := by
      rw [Equiv.apply_symm_apply]
      exact Filter.eventually_of_mem ((hN1o.inter hN2o).mem_nhds ⟨hw1, hw2⟩) (fun w' hw' => hev0 w' hw')
    have hfar : ∀ mn : ℤ × ℤ, mn ≠ mn0 → CS.GTerm P mn (toE6.symm w) = 0 := fun mn hne =>
      GTerm_eq_zero_far P h23 mn z w (hfarz mn hne) hw2'
    have hRc := Rc_caseA P mn0 (toE6.symm w) hev hfar hnc a b
    rw [Equiv.apply_symm_apply] at hRc
    have hev' : gσ P =ᶠ[nhds w] fun w' => sigLoc P mn0 (Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm w')) := by
      rw [Equiv.apply_symm_apply] at hev
      refine hev.mono fun w' h => ?_
      rw [h]
      unfold sigLoc
      beta_reduce
      rw [baseUnit_eq_xOf P h23 mn0 (toE6.symm w')]
    have hdiff : DifferentiableAt ℝ (sigLoc P mn0) X := by
      have : ContDiffAt ℝ ∞ (sigLoc P mn0) X :=
        (ContDiffAt.comp (g := Hb P) (f := xOf P mn0) X (Hb_contDiffAt P _)
          (contDiff_xOf P mn0).contDiffAt).add (contDiffAt_Tarr P X hnc)
      exact this.differentiableAt (by simp)
    have hfd : DifferentiableAt ℝ (fun w' : E6 => Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm w')) w :=
      ((contDiff_Xarr P _ _).differentiable (by simp)) _
    have hu : ∀ k : Fin 6, dH (hσ P) (toE6.symm w) (frameVec P (toE6.symm w) k) = dsig P mn0 k X := by
      intro k
      unfold dH dsig
      rw [Equiv.apply_symm_apply]
      have e1 : (hσ P) ∘ toE6.symm = gσ P := rfl
      rw [e1, hev'.fderiv_eq]
      have hc : fderiv ℝ (fun w' : E6 => sigLoc P mn0 (Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm w'))) w =
          (fderiv ℝ (sigLoc P mn0) X).comp
            (fderiv ℝ (fun w' : E6 => Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm w')) w) :=
        fderiv_comp (g := sigLoc P mn0) (f := fun w' : E6 => Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm w')) w hdiff hfd
      rw [hc]
      have := fderiv_Xarr_frame P (2 * mn0.1) (2 * mn0.2) k w
      rw [ContinuousLinearMap.comp_apply]
      have e2 : frameVec P (toE6.symm w) k = Xf P k w := rfl
      rw [e2, this]
    have hG : Gsigma P (toE6.symm w) ![Xf P a w, Xf P b w] =
        Rc P a b w - starPerp P (toE6.symm w) (dH (hσ P) (toE6.symm w))
          ![frameVec P (toE6.symm w) a, frameVec P (toE6.symm w) b] := by
      have hR : Rc P a b w = RsigAt P (toE6.symm w) ![Xf P a w, Xf P b w] := rfl
      rw [hR]
      unfold RsigAt
      simp only [ContinuousAlternatingMap.add_apply]
      have e3 : ![Xf P a w, Xf P b w] = ![frameVec P (toE6.symm w) a, frameVec P (toE6.symm w) b] := rfl
      rw [e3]
      ring
    rw [hG, hRc, starPerp_eval, hu 3, hu 4, hu 5]
    unfold PhiAB Rform
    have hb : hbarReg P (toE6.symm w) = Hb P (xOf P mn0 X) := by
      rw [hbarReg_eq_Hb, baseUnit_eq_xOf P h23 mn0]
    rw [hb]

end CoefAux2a
end GaugeExtX
end Approx
end EinsteinSmallDiameter
