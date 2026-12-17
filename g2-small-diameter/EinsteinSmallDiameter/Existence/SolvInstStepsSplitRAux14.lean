import EinsteinSmallDiameter.Existence.SolvInstStepsSplitAux9
import EinsteinSmallDiameter.Existence.SolvInstStepsSplitRAux8
import EinsteinSmallDiameter.Existence.SolvInstDiracGardAux4

/-!
# Helpers 14: `step1_v` (estimate (1a)), the bookkeeping of the identity for `𝒟_t`

`step1v_core`: for `v ∈ H¹ × H¹`, `η ∈ H¹(Λ³)` and a decomposition `Pη = f + t r + μ v`
(`f, g` the `𝒴`-pair of `𝔏_t`, `(r, gr)` the `𝒴`-pair of `𝖱η`, `B((P - 𝖱)η) = 0`):
`(𝔻⁽ᵗ⁾ v)₁ = -B(f, g) + (1-t) τ₀⁻¹ (A₁ιη + A₂(f + t r) + τ₀A₂Θ'ιη)`.
The terms `A₂ μ v` cancel (`dirac0_formula`), so no derivative of `v` appears on the right.
`step1v_abs`: the estimate (1a) from the uniform Gårding inequality (`diracGard_unif`).
Abstract in `𝖱` and in the compact remainder (their definitions live in `SolvInstStepsSplitR`).
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace GrpD14

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

variable {D : G2Datum} (O : SolvOps D)

/-- Pure algebra for `step1v_core`. -/
theorem step1v_alg {E : Type*} [AddCommGroup E] [Module ℝ E] (t τi τ : ℝ) (a X m d B : E) :
    (1 - t) • (τi • (a + (X + m) + τ • d)) - B - ((1 - t) • τi) • m =
      -B + ((1 - t) • τi) • (a + X + τ • d) := by
  module

/-- The identity for `𝒟_t`, first component. -/
theorem step1v_core
    (A1 : HF D.toSevenManifold 3 0 →L[ℝ] HF D.toSevenManifold 1 0)
    (A2 : HF D.toSevenManifold 4 0 →L[ℝ] HF D.toSevenManifold 1 0)
    (Th : HF D.toSevenManifold 3 0 →L[ℝ] HF D.toSevenManifold 4 0)
    (hA1 : ∀ w, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      A1 (smH D.toSevenManifold 3 0 w) = smH D.toSevenManifold 1 0 (fun x => SolvOpsAux.sdoA1 D x (w x)))
    (hA2 : ∀ w, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      A2 (smH D.toSevenManifold 4 0 w) = smH D.toSevenManifold 1 0 (fun x => SolvOpsAux.sdoA2 D x (w x)))
    (hTh : ∀ w, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      Th (smH D.toSevenManifold 3 0 w) = smH D.toSevenManifold 4 0 (fun x => SolvOpsAux.dThetaL D x (w x)))
    (t : ℝ) (η : HF D.toSevenManifold 3 1) (v : HVF D.toSevenManifold 1 × HF D.toSevenManifold 0 1)
    (f r : HF D.toSevenManifold 4 0) (g gr : HF D.toSevenManifold 5 0)
    (hP : O.P η = f + t • r + O.mu v) (hdP : O.dP η = g + t • gr)
    (hBR : O.B (O.P η - r, O.dP η - gr) = 0) :
    (O.dirac t v).1 = -O.B (f, g) + ((1 - t) • D.τ₀⁻¹) •
      (A1 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) η) + A2 (f + t • r) +
        D.τ₀ • A2 (Th ((formSCP D.toSevenManifold 3).inclusion (by norm_num) η))) := by
  have hτ : D.τ₀⁻¹ * D.τ₀ = 1 := inv_mul_cancel₀ D.τ₀_ne
  -- dirac t
  have h1 : (O.dirac t v).1 = O.B (O.mu v, 0) - ((1 - t) • D.τ₀⁻¹) • A2 (O.mu v) := by
    rw [GrpC.dirac_affine O t]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, Prod.fst_add,
      Prod.smul_fst]
    rw [GrpF.dirac0_formula O A2 hA2 v, ← GrpC.B_mu_dirac1_aux O v]
    simp only [smul_sub, smul_smul, smul_eq_mul]
    abel_nf
    module
  -- B(μ v, 0)
  have h2 : O.B (O.mu v, 0) = (1 - t) • (D.τ₀⁻¹ • O.a η) - O.B (f, g) := by
    have e : ((O.mu v, (0 : HF D.toSevenManifold 5 0)) :
        HF D.toSevenManifold 4 0 × HF D.toSevenManifold 5 0) =
        (1 - t) • (O.P η, O.dP η) + t • (O.P η - r, O.dP η - gr) - (f, g) := by
      refine Prod.ext ?_ ?_
      · show O.mu v = _
        have : O.mu v = O.P η - f - t • r := by rw [hP]; abel
        rw [this]
        show _ = (1 - t) • O.P η + t • (O.P η - r) - f
        simp only [sub_smul, one_smul, smul_sub]; abel
      · show (0 : HF D.toSevenManifold 5 0) = (1 - t) • O.dP η + t • (O.dP η - gr) - g
        rw [hdP]
        simp only [sub_smul, one_smul, smul_sub, smul_add]; abel
    have hB1 := grpD_B_P O η
    have hs := congrArg O.B e
    rw [hs]
    rw [O.B.map_sub, O.B.map_add, O.B.map_smul, O.B.map_smul, hBR, hB1, smul_zero, add_zero]
  rw [h1, h2, GrpF.a_identity_of_spec O A1 A2 Th hA1 hA2 hTh η, hP]
  have hA : A2 (f + t • r + O.mu v) = A2 (f + t • r) + A2 (O.mu v) := map_add A2 _ _
  rw [hA]
  exact step1v_alg t D.τ₀⁻¹ D.τ₀ _ _ _ _ _

set_option maxHeartbeats 800000 in
/-- Estimate (1a), abstract in `𝖱` and the compact remainder `N`. -/
theorem step1v_abs (Rop : XH O →L[ℝ] YH O)
    (hBR : ∀ x : XH O, O.B ((YH.val O ((Pc O - Rop) x)).fst, (YH.val O ((Pc O - Rop) x)).snd) = 0)
    (N : XH O × VH O → ℝ) (cR : ℝ) (hcR : 0 ≤ cR)
    (hR : ∀ z : XH O × VH O, ‖(YH.val O (Rop z.1)).fst‖ ≤ cR * N z)
    (hι : ∀ z : XH O × VH O, ‖(formSCP D.toSevenManifold 3).inclusion (show (0 : ℝ) ≤ 1 by norm_num)
      (XH.val O z.1)‖ ≤ N z)
    (hv : ∀ z : XH O × VH O, ‖inclDirac D.toSevenManifold (VH.val O z.2)‖ ≤ N z)
    (CG : ℝ) (hCG0 : 0 ≤ CG)
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : HVF D.toSevenManifold 1 × HF D.toSevenManifold 0 1,
      ‖w‖ ≤ CG * (‖O.dirac t w‖ + ‖inclDirac D.toSevenManifold w‖)) :
    ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : XH O × VH O,
      ‖z.2‖ ≤ C * (‖((Pc O - t • Rop).coprod (-(muc O))) z‖ + N z) := by
  obtain ⟨A1, A2, Th, hA1, hA2, hTh⟩ := GrpF.exists_a_ops (D := D)
  set C0 : ℝ := ‖O.B‖ + |D.τ₀⁻¹| * (‖A1‖ + ‖A2‖ * (1 + cR) + |D.τ₀| * ‖A2‖ * ‖Th‖) with hC0
  have hC0nn : 0 ≤ C0 := by positivity
  refine ⟨CG * (C0 + 1), fun t ht z => ?_⟩
  set y : YH O := ((Pc O - t • Rop).coprod (-(muc O))) z with hy
  have hy' : y = Pc O z.1 - t • Rop z.1 - muc O z.2 := by
    rw [hy]; simp [sub_eq_add_neg]
  have hPc : (YH.val O (Pc O z.1)).fst = O.P (XH.val O z.1) ∧
      (YH.val O (Pc O z.1)).snd = O.dP (XH.val O z.1) := (exists_Pc O).choose_spec z.1
  have hMc : (YH.val O (muc O z.2)).fst = O.mu (VH.val O z.2) ∧
      (YH.val O (muc O z.2)).snd = 0 := (exists_muc O).choose_spec z.2
  have hfy : (YH.val O y).fst = O.P (XH.val O z.1) - t • (YH.val O (Rop z.1)).fst - O.mu (VH.val O z.2) := by
    rw [hy']
    have : YH.val O (Pc O z.1 - t • Rop z.1 - muc O z.2) =
        YH.val O (Pc O z.1) - t • YH.val O (Rop z.1) - YH.val O (muc O z.2) := rfl
    rw [this]
    simp only [WithLp.sub_fst, WithLp.smul_fst]
    rw [hPc.1, hMc.1]
  have hgy : (YH.val O y).snd = O.dP (XH.val O z.1) - t • (YH.val O (Rop z.1)).snd := by
    rw [hy']
    have : YH.val O (Pc O z.1 - t • Rop z.1 - muc O z.2) =
        YH.val O (Pc O z.1) - t • YH.val O (Rop z.1) - YH.val O (muc O z.2) := rfl
    rw [this]
    simp only [WithLp.sub_snd, WithLp.smul_snd]
    rw [hPc.2, hMc.2]; simp
  have hBR' := hBR z.1
  have hBRf : (YH.val O ((Pc O - Rop) z.1)).fst = O.P (XH.val O z.1) - (YH.val O (Rop z.1)).fst := by
    have : YH.val O ((Pc O - Rop) z.1) = YH.val O (Pc O z.1) - YH.val O (Rop z.1) := rfl
    rw [this]; simp only [WithLp.sub_fst]; rw [hPc.1]
  have hBRs : (YH.val O ((Pc O - Rop) z.1)).snd = O.dP (XH.val O z.1) - (YH.val O (Rop z.1)).snd := by
    have : YH.val O ((Pc O - Rop) z.1) = YH.val O (Pc O z.1) - YH.val O (Rop z.1) := rfl
    rw [this]; simp only [WithLp.sub_snd]; rw [hPc.2]
  rw [hBRf, hBRs] at hBR'
  have core := step1v_core O A1 A2 Th hA1 hA2 hTh t (XH.val O z.1) (VH.val O z.2)
    (YH.val O y).fst (YH.val O (Rop z.1)).fst (YH.val O y).snd (YH.val O (Rop z.1)).snd
    (by rw [hfy]; abel) (by rw [hgy]; abel) hBR'
  -- the second component of the Dirac pair vanishes on 𝒱
  have hsnd : (O.dirac t (VH.val O z.2)).2 = 0 := by
    rw [GrpC.dirac_snd_aux O t (VH.val O z.2)]
    have hm : admMap O (VH.val O z.2) = 0 := LinearMap.mem_ker.mp (show ↥(VS O) from z.2).2
    exact congrArg Prod.fst hm
  have hYn : ‖YH.val O y‖ = ‖y‖ := rfl
  have hfn : ‖(YH.val O y).fst‖ ≤ ‖y‖ := hYn ▸ WithLp.norm_fst_le (x := YH.val O y)
  have hgn : ‖(YH.val O y).snd‖ ≤ ‖y‖ := hYn ▸ WithLp.norm_snd_le (x := YH.val O y)
  have hBn : ‖O.B ((YH.val O y).fst, (YH.val O y).snd)‖ ≤ ‖O.B‖ * ‖y‖ := by
    refine (O.B.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (ContinuousLinearMap.opNorm_nonneg _))
    rw [Prod.norm_def]; exact max_le hfn hgn
  have hNnn : 0 ≤ N z := (norm_nonneg _).trans (hι z)
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have h1t : ‖(1 - t)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (by linarith)]; linarith
  have htn : ‖t‖ ≤ 1 := by rw [Real.norm_of_nonneg ht0]; exact ht1
  -- bound the inner bracket
  have hin : ‖A1 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) (XH.val O z.1)) +
      A2 ((YH.val O y).fst + t • (YH.val O (Rop z.1)).fst) +
      D.τ₀ • A2 (Th ((formSCP D.toSevenManifold 3).inclusion (by norm_num) (XH.val O z.1)))‖ ≤
      (‖A1‖ + ‖A2‖ * (1 + cR) + |D.τ₀| * ‖A2‖ * ‖Th‖) * (‖y‖ + N z) := by
    have t1 : ‖A1 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) (XH.val O z.1))‖ ≤ ‖A1‖ * N z :=
      (A1.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hι z) (ContinuousLinearMap.opNorm_nonneg _))
    have t2 := A2.le_opNorm ((YH.val O y).fst + t • (YH.val O (Rop z.1)).fst)
    have t2' : ‖(YH.val O y).fst + t • (YH.val O (Rop z.1)).fst‖ ≤ ‖y‖ + cR * N z := by
      refine (norm_add_le _ _).trans (add_le_add hfn ?_)
      rw [norm_smul]
      calc ‖t‖ * ‖(YH.val O (Rop z.1)).fst‖ ≤ 1 * (cR * N z) :=
            mul_le_mul htn (hR z) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    have t3a := Th.le_opNorm ((formSCP D.toSevenManifold 3).inclusion (show (0 : ℝ) ≤ 1 by norm_num)
      (XH.val O z.1))
    have t3b := A2.le_opNorm (Th ((formSCP D.toSevenManifold 3).inclusion (show (0 : ℝ) ≤ 1 by norm_num)
      (XH.val O z.1)))
    have t3 : ‖D.τ₀ • A2 (Th ((formSCP D.toSevenManifold 3).inclusion (by norm_num) (XH.val O z.1)))‖ ≤
        |D.τ₀| * ‖A2‖ * ‖Th‖ * N z := by
      rw [norm_smul, Real.norm_eq_abs]
      have hA2n := ContinuousLinearMap.opNorm_nonneg A2
      have hThn := ContinuousLinearMap.opNorm_nonneg Th
      calc |D.τ₀| * ‖A2 (Th ((formSCP D.toSevenManifold 3).inclusion _ (XH.val O z.1)))‖
          ≤ |D.τ₀| * (‖A2‖ * (‖Th‖ * N z)) := by
            gcongr
            exact t3b.trans (mul_le_mul_of_nonneg_left (t3a.trans
              (mul_le_mul_of_nonneg_left (hι z) hThn)) hA2n)
        _ = _ := by ring
    have hA2n := ContinuousLinearMap.opNorm_nonneg A2
    have hA1n := ContinuousLinearMap.opNorm_nonneg A1
    have hThn := ContinuousLinearMap.opNorm_nonneg Th
    have t2'' : ‖A2 ((YH.val O y).fst + t • (YH.val O (Rop z.1)).fst)‖ ≤ ‖A2‖ * (‖y‖ + cR * N z) :=
      t2.trans (mul_le_mul_of_nonneg_left t2' hA2n)
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) t3).trans ?_
    have hyn : 0 ≤ ‖y‖ := norm_nonneg _
    have hrest : 0 ≤ ‖A1‖ * ‖y‖ + ‖A2‖ * N z + |D.τ₀| * ‖A2‖ * ‖Th‖ * ‖y‖ + ‖A2‖ * cR * ‖y‖ := by positivity
    have e : (‖A1‖ + ‖A2‖ * (1 + cR) + |D.τ₀| * ‖A2‖ * ‖Th‖) * (‖y‖ + N z) =
        ‖A1‖ * N z + ‖A2‖ * (‖y‖ + cR * N z) + |D.τ₀| * ‖A2‖ * ‖Th‖ * N z +
          (‖A1‖ * ‖y‖ + ‖A2‖ * N z + |D.τ₀| * ‖A2‖ * ‖Th‖ * ‖y‖ + ‖A2‖ * cR * ‖y‖) := by ring
    rw [e]
    linarith
  -- the first component
  have hd1 : ‖(O.dirac t (VH.val O z.2)).1‖ ≤ C0 * (‖y‖ + N z) := by
    rw [core]
    have hsc : ‖((1 - t) • D.τ₀⁻¹) • (A1 ((formSCP D.toSevenManifold 3).inclusion (by norm_num)
        (XH.val O z.1)) + A2 ((YH.val O y).fst + t • (YH.val O (Rop z.1)).fst) +
        D.τ₀ • A2 (Th ((formSCP D.toSevenManifold 3).inclusion (by norm_num) (XH.val O z.1))))‖ ≤
        |D.τ₀⁻¹| * ((‖A1‖ + ‖A2‖ * (1 + cR) + |D.τ₀| * ‖A2‖ * ‖Th‖) * (‖y‖ + N z)) := by
      rw [norm_smul, smul_eq_mul, norm_mul, Real.norm_eq_abs (D.τ₀⁻¹)]
      calc ‖(1 - t)‖ * |D.τ₀⁻¹| * _ ≤ 1 * |D.τ₀⁻¹| * ((‖A1‖ + ‖A2‖ * (1 + cR) + |D.τ₀| * ‖A2‖ * ‖Th‖) * (‖y‖ + N z)) := by
            gcongr
            all_goals first | exact h1t | exact hin
        _ = _ := by ring
    have hBn' : ‖-O.B ((YH.val O y).fst, (YH.val O y).snd)‖ ≤ ‖O.B‖ * ‖y‖ := by
      rw [norm_neg]; exact hBn
    refine (norm_add_le _ _).trans ?_
    have hBn0 : 0 ≤ ‖O.B‖ := ContinuousLinearMap.opNorm_nonneg _
    have hyn : 0 ≤ ‖y‖ := norm_nonneg _
    rw [hC0]
    linarith [hBn', hsc, mul_nonneg hBn0 hNnn]
  have hdn : ‖O.dirac t (VH.val O z.2)‖ ≤ C0 * (‖y‖ + N z) := by
    rw [Prod.norm_def, hsnd, norm_zero]
    exact max_le hd1 (by positivity)
  have hG' := hG t ht (VH.val O z.2)
  have hzn : ‖z.2‖ = ‖VH.val O z.2‖ := rfl
  rw [hzn]
  refine hG'.trans ?_
  have hyn : 0 ≤ ‖y‖ := norm_nonneg _
  have := mul_le_mul_of_nonneg_left (add_le_add hdn (hv z)) hCG0
  refine this.trans ?_
  have : C0 * (‖y‖ + N z) + N z ≤ (C0 + 1) * (‖y‖ + N z) := by linarith
  calc CG * (C0 * (‖y‖ + N z) + N z) ≤ CG * ((C0 + 1) * (‖y‖ + N z)) :=
        mul_le_mul_of_nonneg_left this hCG0
    _ = _ := by rw [hy]; ring

end GrpD14
end Existence
end EinsteinSmallDiameter
