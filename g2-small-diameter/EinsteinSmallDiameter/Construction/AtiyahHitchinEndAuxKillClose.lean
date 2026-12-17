import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxKillModel
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxKillSmooth

/-!
# Symbol bounds for the pulled-back metric and Kähler forms on the end (helper file for the C³ bounds of `φ₁`)

`symB_of_exp`: an entry of an exponentially small `C³`-error (all derivatives up to order 3 `≤ C e^{-c|z|²}`) is a symbol of
weight `2`. `symB_pullMetric`, `symB_pullW`: the entries of `pullMetric endMap` and `pullW (W i) endMap` are symbols of weight `2`
on `{T < |z|²}` (`T ≥ max 4 R₁`), by `metric_close`, `triple_close` at orders `≤ 3` and the model weights of `KillModel`.
-/

open scoped ContDiff

namespace EinsteinSmallDiameter.Construction.AHEndAux
open EinsteinSmallDiameter.Construction AHEndModel

theorem exp_le_rho {T : ℝ} (hT : 1 ≤ T) (c : ℝ) (hc : 0 < c) {z : C2} (hz : z ∈ endU T) (k : ℕ) (hk : k ≤ 3) :
    Real.exp (-c * sqNorm z) ≤ c⁻¹ * rho z ^ (2 - (k : ℤ)) := by
  have hr := rho_pos hT hz
  have h1 := one_lt_rho hT hz
  have ht : 0 < sqNorm z := by rw [← rho_sq]; positivity
  have hex : c * sqNorm z < Real.exp (c * sqNorm z) := by
    have := Real.add_one_lt_exp (show c * sqNorm z ≠ 0 by positivity); linarith
  have e1 : Real.exp (-c * sqNorm z) ≤ (c * sqNorm z)⁻¹ := by
    rw [neg_mul, Real.exp_neg]; exact inv_anti₀ (by positivity) hex.le
  refine e1.trans ?_
  have e2 : (sqNorm z)⁻¹ = rho z ^ (-2 : ℤ) := by
    rw [zpow_neg, show (2:ℤ) = ((2:ℕ):ℤ) by norm_num, zpow_natCast, rho_sq]
  rw [mul_inv, e2]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hc.le)
  exact zpow_le_zpow_right₀ h1.le (by omega)

theorem symB_of_exp {T : ℝ} (hT : 1 ≤ T) (c : ℝ) (hc : 0 < c) (Cs : ℕ → ℝ)
    (E : C2 → Fin 4 → Fin 4 → ℝ) (hE : ContDiffOn ℝ 3 E (endU T))
    (hb : ∀ k ≤ 3, ∀ z ∈ endU T, ‖iteratedFDeriv ℝ k E z‖ ≤ Cs k * Real.exp (-c * sqNorm z)) (a b : Fin 4) :
    SymB 3 T 2 (fun z => E z a b) := by
  have hEa := (contDiffOn_pi.1 (contDiffOn_pi.1 hE a)) b
  let L : (Fin 4 → Fin 4 → ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) b).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => Fin 4 → ℝ) a)
  have hL : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, one_mul]
    exact (norm_le_pi_norm (x a) b).trans (norm_le_pi_norm x a)
  have hLE : (fun z => E z a b) = L ∘ E := rfl
  refine ⟨hEa, (∑ k ∈ Finset.range 4, |Cs k|) * c⁻¹, by positivity, fun z hz k hk => ?_⟩
  have hU := endU_open T
  rw [iteratedFDerivWithin_of_isOpen k hU hz, hLE]
  have hcd : ContDiffAt ℝ 3 E z := hE.contDiffAt (hU.mem_nhds hz)
  have h1 := L.norm_iteratedFDeriv_comp_left hcd (by exact_mod_cast hk)
  have h2 := hb k hk z hz
  have h3 := exp_le_rho hT c hc hz k hk
  have hk4 : |Cs k| ≤ ∑ k ∈ Finset.range 4, |Cs k| :=
    Finset.single_le_sum (f := fun k => |Cs k|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
  have hr := zpow_nonneg (rho_pos hT hz).le (2 - (k:ℤ))
  calc ‖iteratedFDeriv ℝ k (L ∘ E) z‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ k E z‖ := h1
    _ ≤ 1 * (Cs k * Real.exp (-c * sqNorm z)) := by gcongr
    _ ≤ |Cs k| * (c⁻¹ * rho z ^ (2 - (k:ℤ))) := by
        rw [one_mul]
        exact (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
          (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))
    _ ≤ _ := by
        have : 0 ≤ c⁻¹ * rho z ^ (2 - (k:ℤ)) := by positivity
        nlinarith

variable (AH : AtiyahHitchinData)

theorem symB_pullMetric {T : ℝ} (hT : 4 ≤ T) (hR : AH.R₁ ≤ T) (a b : Fin 4) :
    SymB 3 T 2 (fun z => pullMetric AH.endMap z a b) := by
  have hT1 : (1:ℝ) ≤ T := by linarith
  have hsub : endU T ⊆ {z : C2 | AH.R₁ < sqNorm z} := fun z hz => lt_of_le_of_lt hR hz
  have hG : ∀ a b, SymB 3 T 2 (fun z => GTN z a b) := fun a b =>
    (symB_Pc hT a b).congr (fun z hz => (GTN_eq_Pc z (by have : T < sqNorm z := hz; linarith) a b).symm)
  set E : C2 → Fin 4 → Fin 4 → ℝ := fun z => pullMetric AH.endMap z - GTN z with hEdef
  have hEc : ContDiffOn ℝ 3 E (endU T) := by
    refine contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun b => ?_
    exact (((pullMetric_smooth_aux AH a b).mono hsub).of_le (by simp)).sub (hG a b).1
  have hb : ∀ k ≤ 3, ∀ z ∈ endU T, ‖iteratedFDeriv ℝ k E z‖ ≤ AH.C k * Real.exp (-AH.c * sqNorm z) :=
    fun k _ z hz => AH.metric_close k z (hsub hz)
  have := (symB_of_exp hT1 AH.c AH.c_pos AH.C E hEc hb a b).add (hG a b)
  exact this.congr (fun z _ => by simp [hEdef])

theorem symB_pullW {T : ℝ} (hT : 4 ≤ T) (hR : AH.R₁ ≤ T) (i : Fin 3) (a b : Fin 4) :
    SymB 3 T 2 (fun z => pullW (AH.W i) AH.endMap z a b) := by
  have hT1 : (1:ℝ) ≤ T := by linarith
  have hsub : endU T ⊆ {z : C2 | AH.R₁ < sqNorm z} := fun z hz => lt_of_le_of_lt hR hz
  have hG : ∀ a b, SymB 3 T 2 (fun z => WTN i z (basis a) (basis b)) := fun a b => symB_WTN hT1 i a b
  set E : C2 → Fin 4 → Fin 4 → ℝ := fun z => pullW (AH.W i) AH.endMap z - fun a b => WTN i z (basis a) (basis b)
    with hEdef
  have hEc : ContDiffOn ℝ 3 E (endU T) := by
    refine contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun b => ?_
    exact (((pullW_smooth_aux AH i a b).mono hsub).of_le (by simp)).sub (hG a b).1
  have hb : ∀ k ≤ 3, ∀ z ∈ endU T, ‖iteratedFDeriv ℝ k E z‖ ≤ AH.C k * Real.exp (-AH.c * sqNorm z) :=
    fun k _ z hz => AH.triple_close i k z (hsub hz)
  have := (symB_of_exp hT1 AH.c AH.c_pos AH.C E hEc hb a b).add (hG a b)
  exact this.congr (fun z _ => by simp [hEdef])

end EinsteinSmallDiameter.Construction.AHEndAux
