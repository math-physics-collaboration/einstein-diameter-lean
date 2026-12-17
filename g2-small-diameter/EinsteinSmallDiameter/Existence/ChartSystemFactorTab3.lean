import EinsteinSmallDiameter.Existence.ChartSystemFactorTab2
import EinsteinSmallDiameter.Existence.ChartSystemFactorAux3
import EinsteinSmallDiameter.Existence.SymbolBridge

/-!
# Factor table check: real-valued stages

Coefficients on increasing tuples of the summands of `facKnat` and the row identity `fc_row` against the integer
model `fcM2` of `ChartSystemFactorTab1.lean`. The final assembly is in `ChartSystemFactor.lean`.
-/

open scoped RealInnerProductSpace
open Module exteriorPower TauCeti

namespace EinsteinSmallDiameter
namespace Existence
open G2 E7

/-- `ι_{e_j}` on 4-forms in increasing coefficients. -/
theorem fc_iota_coef (F : Alt 4) (j : Fin 7) (a : Fin 35) :
    F.curryLeft (E7.e j) (fun i => e (sbIdx3.t a i)) =
      ∑ m, (fcC1 j a m : ℝ) * F (fun i => e (sbIdx4.t m i)) := by
  rw [ContinuousAlternatingMap.curryLeft_apply_apply]
  have h := fcIns_spec j a
  cases hI : fcIns j a with
  | none =>
    rw [hI] at h
    obtain ⟨i, hi⟩ := h
    have : F (Matrix.vecCons (E7.e j) (fun i => e (sbIdx3.t a i))) = 0 := by
      refine F.map_eq_zero_of_eq _ (i := 0) (j := i.succ) ?_ (Fin.succ_ne_zero i).symm
      simp [hi]
    rw [this]
    symm
    refine Finset.sum_eq_zero fun m _ => ?_
    simp [fcC1, hI]
  | some mr =>
    obtain ⟨m0, r⟩ := mr
    rw [hI] at h
    obtain ⟨h1, h2⟩ := h
    have hv : (fun i => e (sbIdx4.t m0 i)) = r.insertNth (E7.e j)
        (fun i => e (sbIdx3.t a i)) := by
      funext i
      refine Fin.succAboveCases r ?_ (fun i' => ?_) i
      · simp [h1]
      · simp [h2]
    have hF := F.map_insertNth r (E7.e j) (fun i => e (sbIdx3.t a i))
    rw [← hv] at hF
    rw [Finset.sum_eq_single m0]
    · have : fcC1 j a m0 = (-1) ^ (r : ℕ) := by simp [fcC1, hI]
      rw [this, hF]
      rw [zsmul_eq_mul]
      push_cast
      rw [← mul_assoc, ← mul_pow]; simp
    · intro m _ hm
      simp [fcC1, hI, hm]
    · simp

/-- `ξ ∧ β` in increasing coefficients. -/
theorem fc_wd_coef (ξ : Fin 7 → ℝ) (β : Alt 2) (a : Fin 35) :
    facWd ξ β (fun i => e (sbIdx3.t a i)) =
      ∑ j, ξ j * ∑ r : Fin 3, if sbIdx3.t a r = j then ((-1 : ℝ) ^ (r : ℕ)) *
        β (fun i => e (sbIdx2.t (fcSub23d a r) i)) else 0 := by
  have hs : (facXiCov ξ).smulRight β =
      ∑ j, ξ j • ((E7.coord j).smulRight β : E7 →L[ℝ] Alt 2) := by
    ext1 v
    simp [facXiCov, ContinuousLinearMap.smulRight_apply, Finset.sum_smul, smul_smul]
  unfold facWd
  rw [hs, map_sum]
  simp only [map_smul, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sbIdx2.dAlt_sub sbIdx3 fcSub23d fcSub23_spec j β a]

theorem fc_iotaZ_coef (Z : Alt 1) (b : Fin 21) :
    facIota (facZvec Z) (fun i => e (sbIdx2.t b i)) = ∑ i : Fin 7, Z (fun _ => E7.e i) * (sbPhi2d i b : ℝ) := by
  have h : facIota (facZvec Z) = ∑ i : Fin 7, Z (fun _ => E7.e i) • facIota (E7.e i) := by
    rw [← facIotaL_apply, facZvec, map_sum]
    simp [facIotaL_apply, map_smul]
  rw [h]
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sbphi2_eq, ← sb_curry_phi]
  rfl
theorem fc_alg (φ : Fin 7 → Fin 21 → ℝ) (sg : Fin 21 → Fin 21 → ℝ) (x : Fin 21 → ℝ) (b : Fin 21) :
    3 / 2 * ∑ i, ((∑ c, (∑ p, sg p c * x p) * φ i c) / 3 * φ i b) - ∑ p, sg p b * x p =
      ∑ p, (∑ i, φ i b * ∑ c, sg p c * φ i c - 2 * sg p b) / 2 * x p := by
  have e1 : ∑ i, ((∑ c, (∑ p, sg p c * x p) * φ i c) / 3 * φ i b) =
      ∑ p, (∑ i, φ i b * ∑ c, sg p c * φ i c) * x p / 3 := by
    have h1 : ∀ i, ((∑ c, (∑ p, sg p c * x p) * φ i c) / 3 * φ i b) =
        ∑ p, ∑ c, (φ i b * (sg p c * φ i c) * x p / 3) := by
      intro i
      rw [Finset.sum_div, Finset.sum_mul]
      calc ∑ c, (∑ p, sg p c * x p) * φ i c / 3 * φ i b
          = ∑ c, ∑ p, (φ i b * (sg p c * φ i c) * x p / 3) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_mul, Finset.sum_div, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => ?_
            ring
        _ = _ := Finset.sum_comm
    have h2 : ∀ p, (∑ i, φ i b * ∑ c, sg p c * φ i c) * x p / 3 =
        ∑ i, ∑ c, (φ i b * (sg p c * φ i c) * x p / 3) := by
      intro p
      rw [Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    simp only [h1, h2]
    exact Finset.sum_comm
  rw [e1, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring


theorem fc_star_coef (F5 : Alt 5) (c : Fin 21) :
    o7.formHodgeStar five_add_two F5 (fun i => e (sbIdx2.t c i)) =
      ∑ p, (sbSg52d p c : ℝ) * F5 (fun i => e (sbIdx5.t p i)) := by
  have := sb_star52 F5 c
  simp only [sbSg52_eq] at this
  exact this

theorem fc_iota_phi (m : Fin 7) (c : Fin 21) :
    facIota (E7.e m) (fun i => e (sbIdx2.t c i)) = (sbPhi2d m c : ℝ) := by
  rw [← sbphi2_eq, ← sb_curry_phi]
  rfl

/-- `(½π₇ - π₁₄)∗₀F₅` in increasing coefficients. -/
theorem fc_beta_coef (F5 : Alt 5) (b : Fin 21) :
    facPi (o7.formHodgeStar five_add_two F5) (fun i => e (sbIdx2.t b i)) =
      ∑ p, (fcQd b p : ℝ) / 2 * F5 (fun i => e (sbIdx5.t p i)) := by
  set γ := o7.formHodgeStar five_add_two F5 with hγ
  unfold facPi facPi7
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.sum_apply, smul_eq_mul]
  have hin : ∀ m : Fin 7, altInner2 γ (facIota (E7.e m)) = ∑ c, γ (fun i => e (sbIdx2.t c i)) * (sbPhi2d m c : ℝ) := by
    intro m
    rw [csym_altInner2_eq_formInner, sbIdx2.inner_sb]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [fc_iota_phi]
  simp only [hin, fc_iota_phi]
  simp only [hγ, fc_star_coef]
  rw [fc_alg (fun i c => (sbPhi2d i c : ℝ)) (fun p c => (sbSg52d p c : ℝ)) (fun p => F5 (fun i => e (sbIdx5.t p i))) b]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hQ := fcQ_eq_row b p
  unfold fcQ at hQ
  have hQ' : ((∑ i : Fin 7, sbPhi2d i b * ∑ c : Fin 21, sbSg52d p c * sbPhi2d i c - 2 * sbSg52d p b : ℤ) : ℝ) = (fcQd b p : ℝ) := by
    exact_mod_cast hQ
  push_cast at hQ'
  rw [hQ']

theorem fc_sum63 (f : Fin 63 → ℝ) : ∑ m, f m =
    ∑ m : Fin 35, f ⟨m.val, by omega⟩ + ∑ p : Fin 21, f ⟨35 + p.val, by omega⟩ +
      ∑ i : Fin 7, f ⟨56 + i.val, by omega⟩ := by
  have h1 := Fin.sum_univ_add (a := 35) (b := 28) f
  have h2 := Fin.sum_univ_add (a := 21) (b := 7) (fun x : Fin 28 => f (Fin.natAdd 35 x))
  rw [show (∑ m : Fin 63, f m) = ∑ m : Fin (35 + 28), f m from rfl, h1, h2, add_assoc]
  rfl

theorem fc_row (j : Fin 7) (a : Fin 35) (t : Alt 4 × Alt 5 × Alt 1) :
    ∑ m, (fcM2 j a m : ℝ) / 2 * sbOut t m =
      (∑ m, (fcC1 j a m : ℝ) * t.1 (fun i => e (sbIdx4.t m i))) +
      (∑ r : Fin 3, if sbIdx3.t a r = j then ((-1 : ℝ) ^ (r : ℕ)) *
        ∑ p, (fcQd (fcSub23d a r) p : ℝ) / 2 * t.2.1 (fun i => e (sbIdx5.t p i)) else 0) -
      (1 / 2 : ℝ) * ∑ r : Fin 3, if sbIdx3.t a r = j then ((-1 : ℝ) ^ (r : ℕ)) *
        ∑ i : Fin 7, t.2.2 (fun _ => E7.e i) * (sbPhi2d i (fcSub23d a r) : ℝ) else 0 := by
  rw [fc_sum63]
  have b1 : ∀ m : Fin 35, (fcM2 j a ⟨m.val, by omega⟩ : ℝ) / 2 * sbOut t ⟨m.val, by omega⟩ =
      (fcC1 j a m : ℝ) * t.1 (fun i => e (sbIdx4.t m i)) := by
    intro m
    simp [fcM2, sbOut, m.isLt]
  have b2 := sb_sparse2 (fun r : Fin 3 => sbIdx3.t a r = j) (fun r => (-1) ^ (r : ℕ))
    (fcSub23d a) fcQd 2 (fun p => t.2.1 (fun i => e (sbIdx5.t p i)))
  have b3 := sb_sparse2 (fun r : Fin 3 => sbIdx3.t a r = j) (fun r => (-1) ^ (r : ℕ))
    (fcSub23d a) (fun x k => sbPhi2d k x) 1 (fun i => t.2.2 (fun _ => E7.e i))
  simp only [Int.cast_pow, Int.cast_neg, Int.cast_one] at b2 b3
  have c3 : (∑ r : Fin 3, if sbIdx3.t a r = j then ((-1 : ℝ) ^ (r : ℕ)) *
        ∑ i : Fin 7, t.2.2 (fun _ => E7.e i) * (sbPhi2d i (fcSub23d a r) : ℝ) else 0) =
      ∑ r : Fin 3, if sbIdx3.t a r = j then ((-1 : ℝ) ^ (r : ℕ)) *
        ∑ k : Fin 7, (sbPhi2d k (fcSub23d a r) : ℝ) / 1 * t.2.2 (fun _ => E7.e k) else 0 := by
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs
    · congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    · rfl
  rw [c3, b2, b3]
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun m _ => b1 m
  · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ¬ (56 + i.val < 35) := by omega
    have h2 : ¬ (56 + i.val < 56) := by omega
    simp [fcM2, sbOut, h1, h2]
    ring

end Existence
end EinsteinSmallDiameter
