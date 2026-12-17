import EinsteinSmallDiameter.Approx.ACoreRefReading3
import EinsteinSmallDiameter.Approx.CFBoundAux5
import EinsteinSmallDiameter.Models.Hypotheses

/-!
# ACoreRefReading4: `C³` bound of `a_F(n₀·(sΛ⁻¹ tProj v))`, uniform in the centre `n₀` (U3)

From the frame bounds of `ACoreRefReading3` (`frame_bound_Atilde`) and the dual coframe `mco` of the fields `Ztan`
(`coord_of_frame`), then composition with `tProj`: `Atil_jets`.
-/

open scoped ContDiff
open Filter

namespace EinsteinSmallDiameter
namespace Approx
namespace ACoreRR

open Construction Existence Nil Curv Curv.CS Curv.CD BulkTorsion Models

/-- Jets of an affine map `t ↦ A + L t`. -/
theorem iter_affine {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (A : G) (L : E3 →L[ℝ] G) (x : E3) :
    ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (fun t : E3 => A + L t) x‖ ≤ ‖A‖ + ‖L‖ * (‖x‖ + 1) := by
  intro i hi
  have hA : 0 ≤ ‖A‖ := norm_nonneg _
  have hL : 0 ≤ ‖L‖ := norm_nonneg _
  have hx : 0 ≤ ‖x‖ := norm_nonneg _
  have hf : ∀ y, fderiv ℝ (fun t : E3 => A + L t) y = L := fun y ↦
    ((L.hasFDerivAt).const_add A).fderiv
  rcases i with _ | i
  · simp only [norm_iteratedFDeriv_zero]
    calc ‖A + L x‖ ≤ ‖A‖ + ‖L x‖ := norm_add_le _ _
      _ ≤ ‖A‖ + ‖L‖ * ‖x‖ := by gcongr; exact L.le_opNorm x
      _ ≤ _ := by nlinarith
  · rw [← norm_iteratedFDeriv_fderiv]
    have e : fderiv ℝ (fun t : E3 => A + L t) = fun _ => L := funext hf
    rw [e]
    rcases i with _ | i
    · simp only [norm_iteratedFDeriv_zero]
      nlinarith
    · rw [iteratedFDeriv_const_of_ne (by omega)]
      simp only [Pi.zero_apply, norm_zero]
      positivity

/-- The dual coframe of `Ztan`: `A_a + L_a t`. -/
noncomputable def mcoA : Fin 3 → (E3 →L[ℝ] ℝ)
  | 0 => EuclideanSpace.proj 0
  | 1 => EuclideanSpace.proj 1
  | 2 => EuclideanSpace.proj 2

noncomputable def mcoL (c : ℝ) : Fin 3 → (E3 →L[ℝ] (E3 →L[ℝ] ℝ))
  | 0 => (((-c) • (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ)).smulRight (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ))
  | 1 => 0
  | 2 => 0

noncomputable def mco (c : ℝ) (a : Fin 3) (t : E3) : E3 →L[ℝ] ℝ := mcoA a + mcoL c a t

theorem contDiff_mco (c : ℝ) (a : Fin 3) : ContDiff ℝ ∞ (mco c a) :=
  contDiff_const.add (mcoL c a).contDiff

theorem hdual_mco (P : Params) (s : ℝ) (t : E3) (φ : E3 →L[ℝ] ℝ) :
    φ = ∑ a, (φ (Ztan P s a t)) • mco (s * P.LT / (P.L2 * P.L3)) a t := by
  ext x
  have hx : x = x 0 • (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) + x 1 • (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) +
      x 2 • (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hx]
  simp only [Fin.sum_univ_three, Ztan, mco, mcoA, mcoL, map_add, map_smul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.zero_apply,
    smul_eq_mul]
  simp
  ring

theorem mco_jets (P : Params) (s E R : ℝ) (hs : 0 ≤ s) (hsE : s ≤ E * P.LT) (t : E3) (ht : ‖t‖ ≤ R) (hR : 0 ≤ R)
    (hE : 0 ≤ E) :
    ∀ a, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (mco (s * P.LT / (P.L2 * P.L3)) a) t‖ ≤
      (‖(EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ)‖ + ‖(EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ)‖ +
        ‖(EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ)‖) +
      (E * ‖(EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ)‖ * ‖(EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ)‖) * (R + 1) := by
  intro a i hi
  have h1 := iter_affine (mcoA a) (mcoL (s * P.LT / (P.L2 * P.L3)) a) t i hi
  have hT := P.LT_pos
  have hc : s * P.LT / (P.L2 * P.L3) ≤ E := by
    rw [div_le_iff₀ (by have := P.L2_pos; have := P.L3_pos; positivity)]
    have h2 := P.L2_ge
    have h3 := P.L3_ge
    have : P.LT * P.LT ≤ P.L2 * P.L3 := by nlinarith
    calc s * P.LT ≤ E * P.LT * P.LT := by nlinarith
      _ ≤ E * (P.L2 * P.L3) := by nlinarith
  have hc0 : 0 ≤ s * P.LT / (P.L2 * P.L3) := by
    have := P.L2_pos; have := P.L3_pos; positivity
  have hp0 : 0 ≤ ‖(EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ)‖ := norm_nonneg _
  have hp1 : 0 ≤ ‖(EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ)‖ := norm_nonneg _
  have hp2 : 0 ≤ ‖(EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ)‖ := norm_nonneg _
  have hA : ‖mcoA a‖ ≤ ‖(EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ)‖ + ‖(EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ)‖ +
        ‖(EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ)‖ := by
    fin_cases a <;> simp [mcoA] <;> linarith
  have hL : ‖mcoL (s * P.LT / (P.L2 * P.L3)) a‖ ≤
      E * ‖(EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ)‖ * ‖(EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ)‖ := by
    fin_cases a
    · show ‖(((-(s * P.LT / (P.L2 * P.L3))) • (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ)).smulRight
        (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ))‖ ≤ _
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, norm_neg, Real.norm_eq_abs,
        abs_of_nonneg hc0]
      have := mul_le_mul_of_nonneg_right hc (mul_nonneg hp1 hp2)
      nlinarith
    · calc ‖mcoL (s * P.LT / (P.L2 * P.L3)) 1‖ = 0 := by simp [mcoL]
        _ ≤ _ := mul_nonneg (mul_nonneg hE hp1) hp2
    · calc ‖mcoL (s * P.LT / (P.L2 * P.L3)) 2‖ = 0 := by simp [mcoL]
        _ ≤ _ := mul_nonneg (mul_nonneg hE hp1) hp2
  refine h1.trans ?_
  have : ‖mcoL (s * P.LT / (P.L2 * P.L3)) a‖ * (‖t‖ + 1) ≤
      (E * ‖(EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ)‖ * ‖(EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ)‖) * (R + 1) :=
    mul_le_mul hL (by linarith) (by positivity) (by positivity)
  linarith

/-- **`C³` bound of `Ã`** at a point `t` of norm `≤ R`, uniform in the centre. -/
theorem Atil_jets_pt (E R : ℝ) (hE : 0 ≤ E) (hR : 0 ≤ R) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (F : Fam) (n₀ : E3) (s : ℝ), 0 ≤ s → s ≤ E * P.LT →
    ∀ t : E3, ‖t‖ ≤ R → ∀ j ≤ 3,
    ‖iteratedFDeriv ℝ j (Atil P F n₀ s) t‖ ≤ K * (Scales.ε P * Real.log (1 / Scales.ε P)) := by
  obtain ⟨C, hC0, hC⟩ := frame_bound_Atilde
  set M : ℝ := (‖(EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ)‖ + ‖(EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ)‖ +
        ‖(EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ)‖) +
      (E * ‖(EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ)‖ * ‖(EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ)‖) * (R + 1)
    with hM
  have hM0 : 0 ≤ M := by positivity
  obtain ⟨K1, hK10, hK1⟩ := coord_of_frame 3 le_rfl M hM0
  set W : ℝ := (max 1 (4 * E)) ^ 3 with hW
  refine ⟨K1 * (W * C), by positivity, fun P h23 hgs F n₀ s hs hsE t ht j hj ↦ ?_⟩
  have hLT := P.LT_pos
  obtain ⟨hf1, -⟩ := eps_log_facts P h23 hgs
  have hε : 0 < Scales.ε P := div_pos P.gs_pos hLT
  have hlog : 0 ≤ Real.log (1 / Scales.ε P) := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le.trans hf1
  set X : ℝ := Scales.ε P * Real.log (1 / Scales.ε P) with hX
  have hX0 : 0 ≤ X := by positivity
  have hB0 : 0 ≤ W * (C * X) := by positivity
  have hu : 4 * s / P.LT ≤ 4 * E := by
    rw [div_le_iff₀ hLT]; nlinarith
  have hu0 : 0 ≤ 4 * s / P.LT := by positivity
  have hfr' : ∀ l : List (Fin 3), l.length ≤ 3 → |DopG (Ztan P s) l (Atil P F n₀ s) t| ≤ W * (C * X) := by
    intro l hl
    have h1 := hC P h23 hgs F n₀ s hs t l hl
    refine h1.trans ?_
    have hm1 : 1 ≤ max 1 (4 * E) := le_max_left _ _
    have hpk : (4 * s / P.LT) ^ l.length ≤ W := by
      calc (4 * s / P.LT) ^ l.length ≤ (max 1 (4 * E)) ^ l.length :=
            pow_le_pow_left₀ hu0 (hu.trans (le_max_right _ _)) _
        _ ≤ (max 1 (4 * E)) ^ 3 := pow_le_pow_right₀ hm1 hl
    exact mul_le_mul hpk le_rfl (by positivity) (by positivity)
  have hR : ∀ a, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (mco (s * P.LT / (P.L2 * P.L3)) a) t‖ ≤ M :=
    mco_jets P s E R hs hsE t ht hR hE
  have := hK1 (Ztan P s) (mco (s * P.LT / (P.L2 * P.L3))) (contDiff_Ztan P s)
    (contDiff_mco _) (fun u φ ↦ hdual_mco P s u φ) t hR (Atil P F n₀ s) (contDiff_Atil P h23 F n₀ s) (W * (C * X)) hB0
    hfr' j hj
  refine this.trans (le_of_eq ?_)
  ring

end ACoreRR
end Approx
end EinsteinSmallDiameter
