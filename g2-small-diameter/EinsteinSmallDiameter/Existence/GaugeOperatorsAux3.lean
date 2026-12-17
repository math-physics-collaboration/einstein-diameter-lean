import EinsteinSmallDiameter.Existence.GaugeOperatorsAux1
import EinsteinSmallDiameter.Existence.GaugeOperatorsAux2
import EinsteinSmallDiameter.Existence.G2Projections
import EinsteinSmallDiameter.Existence.Operators
import EinsteinSmallDiameter.Existence.G2Frame
import EinsteinSmallDiameter.G2.HodgeStar
import Mathlib.Tactic.Linarith

/-!
# Auxiliary facts for `fderiv_Theta_eq_star_opS` (`GaugeOperators.lean`)

* the derivative `D_M ψ₀` of `ψ₀` along a matrix, and `derivAct` under a change of frame;
* `∗₀ 𝖲 (D_M φ₀) = D_M ψ₀` for every matrix `M` (the identity at the standard `φ₀`, from the finite
  checks of `GaugeOperatorsAux1.lean`).
-/

namespace EinsteinSmallDiameter
namespace Existence
open G2 E7

section SumLemmas
open Finset

theorem sum_move3 (f : Fin 7 → Fin 7 → Fin 7 → ℝ) :
    ∑ j, ∑ k, ∑ m, f j k m = ∑ m, ∑ j, ∑ k, f j k m := by
  calc _ = ∑ j, ∑ m, ∑ k, f j k m := Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem sum_L1 (G F : Fin 7 → Fin 7 → Fin 7 → ℝ) (M : Fin 7 → Fin 7 → ℝ) :
    ∑ i, ∑ j, ∑ k, G i j k * ∑ m, M m i * F m j k =
      ∑ n, ∑ l, M n l * ∑ j, ∑ k, F n j k * G l j k := by
  simp only [Finset.mul_sum]
  calc _ = ∑ i, ∑ m, ∑ j, ∑ k, G i j k * (M m i * F m j k) :=
        Finset.sum_congr rfl fun i _ => sum_move3 (fun j k m => G i j k * (M m i * F m j k))
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun l _ => ?_
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        ring

theorem sum_L2 (G F : Fin 7 → Fin 7 → Fin 7 → ℝ) (M : Fin 7 → Fin 7 → ℝ) :
    ∑ i, ∑ j, ∑ k, G i j k * ∑ m, M m j * F i m k =
      ∑ n, ∑ l, M n l * ∑ i, ∑ k, F i n k * G i l k := by
  simp only [Finset.mul_sum]
  -- bring `m` to the front
  calc _ = ∑ m, ∑ i, ∑ j, ∑ k, G i j k * (M m j * F i m k) := by
        calc _ = ∑ i, ∑ j, ∑ m, ∑ k, G i j k * (M m j * F i m k) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
          _ = ∑ i, ∑ m, ∑ j, ∑ k, G i j k * (M m j * F i m k) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
    _ = ∑ m, ∑ j, ∑ i, ∑ k, G i j k * (M m j * F i m k) :=
        Finset.sum_congr rfl fun m _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun l _ => ?_
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        ring

theorem sum_L3 (G F : Fin 7 → Fin 7 → Fin 7 → ℝ) (M : Fin 7 → Fin 7 → ℝ) :
    ∑ i, ∑ j, ∑ k, G i j k * ∑ m, M m k * F i j m =
      ∑ n, ∑ l, M n l * ∑ i, ∑ j, F i j n * G i j l := by
  simp only [Finset.mul_sum]
  calc _ = ∑ m, ∑ i, ∑ j, ∑ k, G i j k * (M m k * F i j m) := by
        calc _ = ∑ i, ∑ j, ∑ m, ∑ k, G i j k * (M m k * F i j m) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
          _ = ∑ i, ∑ m, ∑ j, ∑ k, G i j k * (M m k * F i j m) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
    _ = ∑ m, ∑ k, ∑ i, ∑ j, G i j k * (M m k * F i j m) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        calc _ = ∑ i, ∑ k, ∑ j, G i j k * (M m k * F i j m) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun l _ => ?_
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring

end SumLemmas

section Real

/-- Every continuous linear endomorphism of `ℝ⁷` is `matMap` of its matrix. -/
theorem eq_matMap (b : E7 →L[ℝ] E7) : b = matMap (fun m n => coord m (b (e n))) := by
  ext u : 1
  apply E7.ext
  intro m
  rw [coord_matMap]
  conv_lhs => rw [eq_sum_e u]
  rw [map_sum, map_sum]
  simp only [map_smul, coord_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun n _ => mul_comm _ _

theorem pullAlt_symm_pullAlt {k : ℕ} (A : E7 ≃L[ℝ] E7) (x : Alt k) :
    pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (pullAlt (A : E7 →L[ℝ] E7) x) = x := by
  rw [← pullAlt_comp]
  convert pullAlt_id x using 2
  ext v; simp

theorem pullAlt_pullAlt_symm {k : ℕ} (A : E7 ≃L[ℝ] E7) (x : Alt k) :
    pullAlt (A : E7 →L[ℝ] E7) (pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) x) = x := by
  rw [← pullAlt_comp]
  convert pullAlt_id x using 2
  ext v; simp

theorem derivAct_pullAlt {k : ℕ} (A : E7 ≃L[ℝ] E7) (a b : E7 →L[ℝ] E7)
    (hab : ∀ v, b (A v) = A (a v)) (ω : Alt k) :
    derivAct a (pullAlt (A : E7 →L[ℝ] E7) ω) = pullAlt (A : E7 →L[ℝ] E7) (derivAct b ω) := by
  classical
  ext v
  rw [derivAct_apply, pullAlt_apply, derivAct_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [pullAlt_apply]
  congr 1
  funext x
  by_cases h : x = i
  · subst h; simp [hab]
  · simp [Function.update_of_ne h]

/-- `∑_{ijk} G_{ijk} (D_Mφ₀)_{ijk} = ∑_{nl} M_{nl} Ac(n,l,G)`. -/
theorem sum_P (M : Fin 7 → Fin 7 → ℝ) (G : Fin 7 → Fin 7 → Fin 7 → ℤ) :
    ∑ i, ∑ j, ∑ k, (G i j k : ℝ) * derivAct (matMap M) phi0 ![e i, e j, e k] =
      ∑ n, ∑ l, M n l * (Ac n l G : ℝ) := by
  have hAc : ∀ n l, (Ac n l G : ℝ) =
      (∑ j, ∑ k, (phiC n j k : ℝ) * (G l j k : ℝ)) +
      (∑ i, ∑ k, (phiC i n k : ℝ) * (G i l k : ℝ)) +
      (∑ i, ∑ j, (phiC i j n : ℝ) * (G i j l : ℝ)) := by
    intro n l
    simp only [Ac, ← sum7_eq]
    push_cast
    rfl
  simp only [derivAct_matMap_e, hAc, Finset.sum_add_distrib, mul_add]
  rw [sum_L1 (fun i j k => (G i j k : ℝ)) (fun a b c => (phiC a b c : ℝ)) M,
    sum_L2 (fun i j k => (G i j k : ℝ)) (fun a b c => (phiC a b c : ℝ)) M,
    sum_L3 (fun i j k => (G i j k : ℝ)) (fun a b c => (phiC a b c : ℝ)) M]

theorem main_sum (P F ε : Fin 7 → Fin 7 → Fin 7 → ℝ) (Ψ : Fin 7 → Fin 7 → Fin 7 → Fin 7 → ℝ)
    (t : ℝ) (u : Fin 7 → ℝ) :
    ∑ i, ∑ j, ∑ k, (-P i j k + 7 / 3 * (3 * t / 7 * F i j k) +
        2 * ∑ m, 2 * u m / 4 * Ψ m i j k) * -(ε i j k) =
      ∑ i, ∑ j, ∑ k, ε i j k * P i j k - t * ∑ i, ∑ j, ∑ k, F i j k * ε i j k -
        ∑ m, u m * ∑ i, ∑ j, ∑ k, Ψ m i j k * ε i j k := by
  have key : ∀ i j k, (-P i j k + 7 / 3 * (3 * t / 7 * F i j k) +
        2 * ∑ m, 2 * u m / 4 * Ψ m i j k) * -(ε i j k) =
      ε i j k * P i j k - t * (F i j k * ε i j k) - ∑ m, u m * (Ψ m i j k * ε i j k) := by
    intro i j k
    have h1 : 2 * ∑ m, 2 * u m / 4 * Ψ m i j k = ∑ m, u m * Ψ m i j k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
    have h2 : (∑ m, u m * Ψ m i j k) * -(ε i j k) = - ∑ m, u m * (Ψ m i j k * ε i j k) := by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun m _ => by ring
    rw [add_mul, add_mul, h1, h2]
    ring
  have h4 : ∑ i, ∑ j, ∑ k, ∑ m, u m * (Ψ m i j k * ε i j k) =
      ∑ m, u m * ∑ i, ∑ j, ∑ k, Ψ m i j k * ε i j k := by
    simp only [Finset.mul_sum]
    calc _ = ∑ i, ∑ j, ∑ m, ∑ k, u m * (Ψ m i j k * ε i j k) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ i, ∑ m, ∑ j, ∑ k, u m * (Ψ m i j k * ε i j k) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  simp only [key, Finset.sum_sub_distrib]
  rw [h4]
  simp only [← Finset.mul_sum]

theorem final_alg (M : Fin 7 → Fin 7 → ℝ) (A R : Fin 7 → Fin 7 → ℝ)
    (Phi : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (W : Fin 7 → ℝ) (ψJ : ℝ) (δ : Fin 7 → Fin 7 → ℝ) (hδ : ∀ n l, δ n l = if n = l then 1 else 0)
    (hyp : ∀ n l, -A n l - 6 * δ n l * ψJ + 6 * ∑ m, Phi n m l * W m = -6 * R n l) :
    ((3 : ℕ).factorial : ℝ)⁻¹ * (∑ n, ∑ l, M n l * A n l - (∑ n, M n n) * (-6 * ψJ) -
      ∑ m, (∑ n, ∑ l, M n l * Phi n m l) * (6 * W m)) = ∑ n, ∑ l, M n l * R n l := by
  have h6 : ((3 : ℕ).factorial : ℝ)⁻¹ = 6⁻¹ := by norm_num [Nat.factorial]
  have hR : ∀ n l, R n l = (A n l + 6 * δ n l * ψJ - 6 * ∑ m, Phi n m l * W m) / 6 := by
    intro n l; have := hyp n l; linarith
  have ht : ∑ n, M n n = ∑ n, ∑ l, M n l * δ n l := by
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [hδ]
  have hm : ∑ m, (∑ n, ∑ l, M n l * Phi n m l) * (6 * W m) =
      ∑ n, ∑ l, M n l * (6 * ∑ m, Phi n m l * W m) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    calc _ = ∑ n, ∑ m, ∑ l, M n l * Phi n m l * (6 * W m) := Finset.sum_comm
      _ = ∑ n, ∑ l, ∑ m, M n l * Phi n m l * (6 * W m) :=
          Finset.sum_congr rfl fun n _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun l _ => ?_
          exact Finset.sum_congr rfl fun m _ => by ring
  rw [h6, ht, hm]
  calc 6⁻¹ * (∑ n, ∑ l, M n l * A n l - (∑ n, ∑ l, M n l * δ n l) * (-6 * ψJ) -
        ∑ n, ∑ l, M n l * (6 * ∑ m, Phi n m l * W m))
      = 6⁻¹ * (∑ n, ∑ l, M n l * A n l - ∑ n, ∑ l, M n l * δ n l * (-6 * ψJ) -
        ∑ n, ∑ l, M n l * (6 * ∑ m, Phi n m l * W m)) := by
        simp only [Finset.sum_mul]
    _ = 6⁻¹ * ∑ n, ∑ l, (M n l * A n l - M n l * δ n l * (-6 * ψJ) -
        M n l * (6 * ∑ m, Phi n m l * W m)) := by
        simp only [Finset.sum_sub_distrib]
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hR n l]; ring

theorem opS_apply_e (P : Alt 3) (i j k : Fin 7) :
    opS P ![e i, e j, e k] = - P ![e i, e j, e k] +
      (7 / 3 : ℝ) * (altInner3 P phi0 / 7 * phiC i j k) +
      2 * ∑ m, altInner3 P (iotaPsi m) / 4 * psiC m i j k := by
  simp only [opS, pi1, pi7, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply, phi0_e, iotaPsi_e,
    smul_eq_mul]

theorem altInner3_P_phi0 (M : Fin 7 → Fin 7 → ℝ) :
    altInner3 (derivAct (matMap M) phi0) phi0 = 3 * ∑ n, M n n := by
  have h := sum_P M (fun i j k => phiC i j k)
  simp only [Ac_phi] at h
  have e1 : ∑ n, ∑ l, M n l * ((18 * dl n l : ℤ) : ℝ) = 18 * ∑ n, M n n := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => ?_
    simp [dl]
    try ring
  rw [e1] at h
  unfold altInner3
  simp only [phi0_e]
  have : ∑ i, ∑ j, ∑ k, derivAct (matMap M) phi0 ![e i, e j, e k] * (phiC i j k : ℝ) =
      18 * ∑ n, M n n := by
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [this]; ring

theorem altInner3_P_iotaPsi (M : Fin 7 → Fin 7 → ℝ) (m : Fin 7) :
    altInner3 (derivAct (matMap M) phi0) (iotaPsi m) = 2 * ∑ n, ∑ l, M n l * phiC n m l := by
  have h := sum_P M (fun i j k => psiC m i j k)
  simp only [Ac_psi] at h
  have h2 : ∑ n, ∑ l, M n l * ((12 * phiC n m l : ℤ) : ℝ) =
      12 * ∑ n, ∑ l, M n l * phiC n m l := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
    push_cast; ring
  unfold altInner3
  simp only [iotaPsi_e]
  have : ∑ i, ∑ j, ∑ k, derivAct (matMap M) phi0 ![e i, e j, e k] * (psiC m i j k : ℝ) =
      12 * ∑ n, ∑ l, M n l * phiC n m l := by
    rw [← h2, ← h]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [this]; ring

theorem psi_eps_real (m a b c d : Fin 7) (h1 : a < b) (h2 : b < c) (h3 : c < d) :
    ∑ i, ∑ j, ∑ k, (psiC m i j k : ℝ) * (eps7 i j k a b c d : ℝ) = 6 * (Wc m a b c d : ℝ) := by
  have h := psi_eps m a b c d h1 h2 h3
  simp only [← sum7_eq] at h
  have := congrArg (Int.cast : ℤ → ℝ) h
  push_cast at this
  exact this

theorem rhs_eq (M : Fin 7 → Fin 7 → ℝ) (a b c d : Fin 7) :
    ∑ m, (M m a * psiC m b c d + M m b * psiC a m c d + M m c * psiC a b m d +
        M m d * psiC a b c m) = ∑ n, ∑ l, M n l * (Rc n l a b c d : ℝ) := by
  simp only [Rc, dl]
  push_cast
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1; congr 1; congr 1
  all_goals
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [mul_comm, mul_left_comm]

theorem star_opS_derivAct_phi0 (M : Fin 7 → Fin 7 → ℝ) :
    o7.formHodgeStar (deg7 (show 3 + 4 = 7 from rfl)) (opS (derivAct (matMap M) phi0)) =
      derivAct (matMap M) psi0 := by
  refine ext_increasing _ _ (fun J hJ => ?_)
  have hJ0 : J 0 < J 1 := hJ (by decide)
  have hJ1 : J 1 < J 2 := hJ (by decide)
  have hJ2 : J 2 < J 3 := hJ (by decide)
  rw [formHodgeStar_expand (show 3 + 4 = 7 from rfl) _ (fun i => e (J i))]
  simp only [vol_append_34]
  have hf : ∀ a : Fin 3 → Fin 7, ecoef (opS (derivAct (matMap M) phi0)) a =
      opS (derivAct (matMap M) phi0) ![e (a 0), e (a 1), e (a 2)] := by
    intro a; unfold ecoef; congr 1; funext x; fin_cases x <;> rfl
  simp only [hf]
  rw [sum_pi_three]
  have hJ' : (fun i => e (J i)) = ![e (J 0), e (J 1), e (J 2), e (J 3)] := by
    funext x; fin_cases x <;> rfl
  conv_rhs => rw [hJ', derivAct_matMap_psi_e, rhs_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, opS_apply_e,
    altInner3_P_phi0, altInner3_P_iotaPsi]
  rw [main_sum (fun i j k => derivAct (matMap M) phi0 ![e i, e j, e k]) (fun i j k => (phiC i j k : ℝ))
    (fun i j k => (eps7 i j k (J 0) (J 1) (J 2) (J 3) : ℝ)) (fun m i j k => (psiC m i j k : ℝ))
    (∑ n, M n n) (fun m => ∑ n, ∑ l, M n l * phiC n m l)]
  rw [sum_P M (fun i j k => eps7 i j k (J 0) (J 1) (J 2) (J 3)),
    phi_eps_psi_real (J 0) (J 1) (J 2) (J 3) hJ0 hJ1 hJ2]
  simp only [psi_eps_real _ (J 0) (J 1) (J 2) (J 3) hJ0 hJ1 hJ2]
  refine final_alg M (fun n l => (Ac n l (fun i j k => eps7 i j k (J 0) (J 1) (J 2) (J 3)) : ℝ))
    (fun n l => (Rc n l (J 0) (J 1) (J 2) (J 3) : ℝ)) (fun n m l => (phiC n m l : ℝ))
    (fun m => (Wc m (J 0) (J 1) (J 2) (J 3) : ℝ)) (psiC (J 0) (J 1) (J 2) (J 3) : ℝ)
    (fun n l => (dl n l : ℝ)) (fun n l => by simp [dl]) (fun n l => ?_)
  have h := gauge_check n l (J 0) (J 1) (J 2) (J 3) hJ0 hJ1 hJ2
  simp only [← sum7_eq] at h
  have := congrArg (Int.cast : ℤ → ℝ) h
  push_cast at this
  simpa using this

/-- `∗₀ 𝖲 (D_b φ₀) = D_b ψ₀` for every linear map `b`. -/
theorem star_opS_derivAct (b : E7 →L[ℝ] E7) :
    o7.formHodgeStar (deg7 (show 3 + 4 = 7 from rfl)) (opS (derivAct b phi0)) = derivAct b psi0 := by
  have := star_opS_derivAct_phi0 (fun m n => coord m (b (e n)))
  rw [← eq_matMap b] at this
  exact this

end Real
end Existence
end EinsteinSmallDiameter
