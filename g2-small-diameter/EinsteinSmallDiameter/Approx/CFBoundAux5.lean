import EinsteinSmallDiameter.Approx.CFBoundAux4

/-!
# Frame derivatives of the base part `h̄^r` of the potentials (helper of `CFBound.lean`)

`wBase`, `fderiv_base_frame`: on functions of `x = (y⁴,y⁵)/2` the frame is `E₄ = (2L₂)⁻¹∂₁`, `E₅ = (2L₂)⁻¹∂₂`, others `0`.
`cfb_base_dbound`: `|E_l h̄^r| ≤ C ε log(1/ε) ρ^{-|l|}` for `|l| ≤ 3`, `0 < ρ ≤ L_b`.
-/

open scoped ContDiff
open Filter
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Existence EinsteinSmallDiameter.Nil
namespace EinsteinSmallDiameter.Approx.BulkTorsion
open Construction Existence Nil Curv Curv.CS Curv.CD Assembly.Potentials

section Base

/-- The frame fields transported to the base `x = (y⁴, y⁵)/2`: `E₄ ↦ (2L₂)⁻¹∂_{x¹}`, `E₅ ↦ (2L₂)⁻¹∂_{x²}`, others `0`. -/
noncomputable def wBase (P : Params) : Fin 6 → E2 → E2
  | 3 => fun _ ↦ (1 / (2 * P.L2)) • (EuclideanSpace.single (0 : Fin 2) (1:ℝ))
  | 4 => fun _ ↦ (1 / (2 * P.L2)) • (EuclideanSpace.single (1 : Fin 2) (1:ℝ))
  | _ => fun _ ↦ 0

theorem fderiv_base_frame (P : Params) (i : Fin 6) (z : E6) :
    fderiv ℝ (fun w : E6 => baseUnit P (toE6.symm w)) z (Xf P i z) = wBase P i (baseUnit P (toE6.symm z)) := by
  have hd : DifferentiableAt ℝ (fun w : E6 => baseUnit P (toE6.symm w)) z :=
    ((contDiff_baseUnit P).differentiable (by simp)) z
  have hL2 := P.L2_pos
  have hL3 := P.L3_pos
  have hu := cfb_hasDerivAt_line z (Xf P i z)
  ext j
  fin_cases j
  · simp only [Fin.zero_eta]
    rw [cfb_fderiv_apply_line _ z (Xf P i z) hd 0 (fun t => P.L2 * ((z + t • Xf P i z) 3) / (2 * P.L2))
      (P.L2 * (Xf P i z) 3 / (2 * P.L2)) (by simpa using ((hu 3).const_mul P.L2).div_const (2 * P.L2))
      (fun t => by simp [baseUnit, toE6_symm_y4])]
    fin_cases i <;> simp [Xf, frameVec, wBase, hL2.ne'] <;> field_simp
  · simp only [Fin.mk_one]
    rw [cfb_fderiv_apply_line _ z (Xf P i z) hd 1 (fun t => P.L3 * ((z + t • Xf P i z) 4) / (2 * P.L2))
      (P.L3 * (Xf P i z) 4 / (2 * P.L2)) (by simpa using ((hu 4).const_mul P.L3).div_const (2 * P.L2))
      (fun t => by simp [baseUnit, toE6_symm_y5])]
    fin_cases i <;> simp [Xf, frameVec, wBase, hL3.ne', hL2.ne'] <;> field_simp


/-- The base potential `H̄(x) = 2ε(greenR1(x) − log(L₂/2L_T)·S(x))`, `h̄^r = H̄(x(y))`. -/
noncomputable def Hb (P : Params) (x : E2) : ℝ :=
  2 * Scales.ε P * (greenR1 x - Real.log (P.L2 / (2 * P.LT)) * Ssum x)

theorem hbarReg_eq_Hb (P : Params) (y : H) : hbarReg P y = Hb P (baseUnit P y) := rfl

theorem Hb_contDiffAt (P : Params) (x : E2) : ContDiffAt ℝ ∞ (Hb P) x :=
  contDiffAt_const.mul ((contDiffAt_greenR1 x).sub (contDiffAt_const.mul (contDiffAt_Ssum x)))

theorem Hb_iter_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), ∀ k ≤ 3, ∀ x : E2,
    ‖iteratedFDeriv ℝ k (Hb P) x‖ ≤ C * Scales.ε P * (1 + |Real.log (P.L2 / (2 * P.LT))|) := by
  obtain ⟨Cg, hCg0, hCg⟩ := greenR1_bound
  obtain ⟨CS, hCS0, hCS⟩ := Ssum_bound
  refine ⟨2 * (Cg + CS), by positivity, fun P k hk x => ?_⟩
  have hε : 0 ≤ Scales.ε P := (div_pos P.gs_pos P.LT_pos).le
  set ℓ := Real.log (P.L2 / (2 * P.LT)) with hℓ
  have e : Hb P = (2 * Scales.ε P) • (greenR1 - ℓ • Ssum) := by
    funext x; simp [Hb, ℓ]
  have hg : ContDiffAt ℝ k greenR1 x := (contDiffAt_greenR1 x).of_le (by exact_mod_cast le_top)
  have hS : ContDiffAt ℝ k Ssum x := (contDiffAt_Ssum x).of_le (by exact_mod_cast le_top)
  have hSs : ContDiffAt ℝ k (ℓ • Ssum) x := hS.const_smul ℓ
  have hdiff : ContDiffAt ℝ k (greenR1 - ℓ • Ssum) x := hg.sub hSs
  rw [e, iteratedFDeriv_const_smul_apply hdiff, iteratedFDeriv_sub_apply hg hSs,
    iteratedFDeriv_const_smul_apply hS, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 := hCg k hk x
  have h2 := hCS k hk x
  have h3 : ‖iteratedFDeriv ℝ k greenR1 x - ℓ • iteratedFDeriv ℝ k Ssum x‖ ≤ (Cg + CS) * (1 + |ℓ|) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [abs_nonneg ℓ, mul_le_mul_of_nonneg_left h2 (abs_nonneg ℓ)]
  nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ 2 * Scales.ε P)]


theorem Lb_eq (P : Params) (h23 : P.L2 = P.L3) : Scales.Lb P = P.L2 := by
  unfold Scales.Lb; rw [← h23, Real.sqrt_mul_self P.L2_pos.le]

/-- `ε`-facts: `log 2 ≤ log(1/ε)`, `0 ≤ log(L₂/2L_T) ≤ ½log(1/ε)`, `log(4L₂/L_T) ≤ (5/2) log(1/ε)`. -/
theorem eps_log_facts (P : Params) (h23 : P.L2 = P.L3) (hgs : P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi) :
    Real.log 2 ≤ Real.log (1 / Scales.ε P) ∧ 0 ≤ Real.log (P.L2 / (2 * P.LT)) ∧
    2 * Real.log (P.L2 / (2 * P.LT)) ≤ Real.log (1 / Scales.ε P) ∧
    2 * Real.log (4 * P.L2 / P.LT) ≤ 5 * Real.log (1 / Scales.ε P) :=
  fcC_log P.L2 P.LT (Scales.ε P) P.LT_pos P.L2_ge (div_pos P.gs_pos P.LT_pos) (fcC_hrel P h23 hgs)

theorem cfb_base_dbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (z : E6) (l : List (Fin 6)), l.length ≤ 3 →
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ Scales.Lb P →
    |DIter P l (fun w => hbarReg P (toE6.symm w)) z| ≤
      C * (Scales.ε P * Real.log (1 / Scales.ε P)) * ρ⁻¹ ^ l.length := by
  obtain ⟨CH, hCH0, hCH⟩ := Hb_iter_bound
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨CH * (1 / Real.log 2 + 1) * (3 / 2) ^ 3, by positivity, fun P h23 hgs z l hl ρ hρ hρL => ?_⟩
  obtain ⟨hf1, hf2, hf3, -⟩ := eps_log_facts P h23 hgs
  set ℓ := Real.log (1 / Scales.ε P) with hℓ
  set m := l.length with hm
  have hε : 0 < Scales.ε P := div_pos P.gs_pos P.LT_pos
  have hL2 := P.L2_pos
  have hρL2 : ρ ≤ P.L2 := by rwa [Lb_eq P h23] at hρL
  have hfun : (fun w => hbarReg P (toE6.symm w)) = Hb P ∘ (fun w : E6 => baseUnit P (toE6.symm w)) := rfl
  have hconst : ∀ a : Fin 6, ∃ c : E2, wBase P a = (fun _ => c) ∧ ‖c‖ ≤ 1 / (2 * P.L2) := by
    intro a
    have hn : ∀ i : Fin 2, ‖(1 / (2 * P.L2)) • (EuclideanSpace.single i (1:ℝ) : E2)‖ ≤ 1 / (2 * P.L2) := fun i => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; simp
    fin_cases a
    · exact ⟨0, rfl, by simp; positivity⟩
    · exact ⟨0, rfl, by simp; positivity⟩
    · exact ⟨0, rfl, by simp; positivity⟩
    · exact ⟨_, rfl, hn 0⟩
    · exact ⟨_, rfl, hn 1⟩
    · exact ⟨0, rfl, by simp; positivity⟩
  have hW : ∀ a, ContDiff ℝ ∞ (wBase P a) := fun a => by
    obtain ⟨c, hc, -⟩ := hconst a; rw [hc]; exact contDiff_const
  have h0 : ∀ a, ‖wBase P a (baseUnit P (toE6.symm z))‖ ≤ 1 / (2 * P.L2) := fun a => by
    obtain ⟨c, hc, hn⟩ := hconst a; rw [hc]; exact hn
  have h1 : ∀ a, ‖iteratedFDeriv ℝ 1 (wBase P a) (baseUnit P (toE6.symm z))‖ ≤ 1 / (2 * P.L2) * (1 : ℝ)⁻¹ := fun a => by
    obtain ⟨c, hc, -⟩ := hconst a; rw [hc, iteratedFDeriv_const_of_ne (by norm_num)]; simp; positivity
  have h2 : ∀ a (k : ℕ), iteratedFDeriv ℝ (k + 2) (wBase P a) (baseUnit P (toE6.symm z)) = 0 := fun a k => by
    obtain ⟨c, hc, -⟩ := hconst a; rw [hc, iteratedFDeriv_const_of_ne (by omega)]; rfl
  have key : DIter P l (Hb P ∘ fun w : E6 => baseUnit P (toE6.symm w)) z =
      Dop (wBase P) l (Hb P) (baseUnit P (toE6.symm z)) :=
    DIter_comp_intertwine P (wBase P) hW _ (contDiff_baseUnit P) (fun a z => fderiv_base_frame P a z)
      isOpen_univ (Hb P) (fun c _ => Hb_contDiffAt P c) l z (Set.mem_univ _)
  have hℓ0 : |Real.log (P.L2 / (2 * P.LT))| ≤ ℓ := by rw [abs_of_nonneg hf2]; linarith
  have hB0 : 0 ≤ CH * Scales.ε P * (1 + |Real.log (P.L2 / (2 * P.LT))|) := by positivity
  have hdop := cfb_dop_bound (wBase P) (baseUnit P (toE6.symm z)) 1 (1 / (2 * P.L2)) one_pos (by positivity)
    hW h0 h1 h2 l (Hb P) 0 0 (CH * Scales.ε P * (1 + |Real.log (P.L2 / (2 * P.LT))|))
    (Hb_contDiffAt P _) hB0 (by simpa using hl) (fun j hj => by
      have := hCH P j (by omega) (baseUnit P (toE6.symm z))
      simpa using this) 0 le_rfl
  rw [hfun, key]
  simp only [norm_iteratedFDeriv_zero, inv_one, one_pow, mul_one] at hdop
  rw [← Real.norm_eq_abs]
  refine hdop.trans ?_
  have hinv : 1 / P.L2 ≤ ρ⁻¹ := by
    rw [one_div]; exact inv_anti₀ hρ hρL2
  have h3m : (3 * (1 / (2 * P.L2))) ^ m ≤ (3 / 2) ^ 3 * ρ⁻¹ ^ m := by
    have e : 3 * (1 / (2 * P.L2)) = (3 / 2) * (1 / P.L2) := by field_simp
    rw [e, mul_pow]
    apply mul_le_mul (pow_le_pow_right₀ (by norm_num) hl) (pow_le_pow_left₀ (by positivity) hinv m)
      (by positivity) (by positivity)
  have h1ℓ : 1 + |Real.log (P.L2 / (2 * P.LT))| ≤ (1 / Real.log 2 + 1) * ℓ := by
    have : 1 ≤ ℓ / Real.log 2 := by rw [le_div_iff₀ hl2]; linarith
    have e : (1 / Real.log 2 + 1) * ℓ = ℓ / Real.log 2 + ℓ := by field_simp
    rw [e]
    have := hℓ0
    linarith
  calc (3 * (1 / (2 * P.L2))) ^ m * (CH * Scales.ε P * (1 + |Real.log (P.L2 / (2 * P.LT))|))
      ≤ ((3 / 2) ^ 3 * ρ⁻¹ ^ m) * (CH * Scales.ε P * ((1 / Real.log 2 + 1) * ℓ)) := by
        apply mul_le_mul h3m _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left h1ℓ (by positivity)
    _ = _ := by ring

end Base

end EinsteinSmallDiameter.Approx.BulkTorsion
