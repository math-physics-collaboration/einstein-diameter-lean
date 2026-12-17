import EinsteinSmallDiameter.Existence.PairChartFactorAux2

/-!
# Pair bridge, part 2: the `d*` row and the assembly of `pcs_bridge`

`pb_snd`: `(symDH φ₀ j x).2 = -x₁(e_j)`; `pb_fst`: the first component in rows `m < 7`;
`pb_bridge`: `pcs_bridge` with `a = b = c = 1`.
-/

open Metric Set
open scoped NNReal ENNReal Manifold ContDiff RealInnerProductSpace
open Module exteriorPower TauCeti

namespace EinsteinSmallDiameter
namespace Existence
open G2 E7

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-! ### the `d*` row -/

/-- Increasing 7-tuples: just the identity. -/
def pbIdx7 : SBIdx 7 1 where
  t _ i := i
  mono := by intro n; exact strictMono_id
  inj := by intro a b _; exact Subsingleton.elim a b
  card := by decide

theorem pb_star7 (om : Alt 7) :
    o7.formHodgeStar (deg7 (rfl : 7 + 0 = 7)) om ![] = - om (fun i => e i) := by
  rw [pbIdx7.star_sb (rfl : 7 + 0 = 7) om ![]]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  have h1 : (fun i : Fin 7 => e (pbIdx7.t default i)) = fun i => e i := rfl
  have h2 : (Fin.append (fun i : Fin 7 => e (pbIdx7.t default i)) (![] : Fin 0 → E7) ∘
      Fin.cast (rfl : 7 = 7 + 0)) = fun i => e i := by
    funext i
    simp [Fin.append_right_nil]
    rfl
  rw [h2, h1, vol_e_id]
  ring

noncomputable def pbAlt6 : (E7 →L[ℝ] Alt 6) →L[ℝ] Alt 7 :=
  ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E7 ℝ

theorem pb_sg1 : ∀ j n : Fin 7, sbSg (rfl : 1 + 6 = 7) (sbIdx1.t n) (fun i : Fin 6 => j.succAbove i) =
    if n = j then -(-1) ^ (j : ℕ) else 0 := by decide +kernel

theorem pb_snd (j : Fin 7) (x : Alt 1 × Alt 0) :
    (symDH stdPhi j x).2 ![] = - x.1 ![E7.e j] := by
  set gam : Alt 6 := o7.formHodgeStar (deg7 (rfl : 1 + 6 = 7)) x.1 with hgam
  have hF : (fun y : E7 => starφ stdPhi one_add_six
      (((show EuclideanSpace ℝ (Fin 7) from y) j) • x.1)) = fun q : E7 => (E7.coord j q) • gam := by
    funext y
    rw [sb_starφ, map_smul]
    rfl
  have hd : HasFDerivAt (fun q : E7 => (E7.coord j q) • gam) ((E7.coord j).smulRight gam) 0 :=
    (E7.coord j).hasFDerivAt.smul_const gam
  have hm : atPoint (k := 7) (TauCeti.mextDeriv (fun y : E7 => starφ stdPhi one_add_six
      (((show EuclideanSpace ℝ (Fin 7) from y) j) • x.1))) 0 = pbAlt6 ((E7.coord j).smulRight gam) := by
    rw [hF]
    show TauCeti.mextDeriv (show TauCeti.RoughForm 𝓘₇ E7 ℝ 6 from fun q : E7 => (E7.coord j q) • gam) 0 = _
    rw [TauCeti.mextDeriv_eq_extDeriv]
    show pbAlt6 (fderiv ℝ (fun q : E7 => (E7.coord j q) • gam) 0) = _
    rw [hd.fderiv]
  show codiff1 (M := E7) (fun _ => stdPhi) (fun p : E7 => ((show EuclideanSpace ℝ (Fin 7) from p) j) • x.1) 0 = _
  unfold codiff1
  show -(starφ stdPhi seven_add_zero (atPoint (k := 7) (TauCeti.mextDeriv (fun y : E7 => starφ stdPhi one_add_six
      (((show EuclideanSpace ℝ (Fin 7) from y) j) • x.1))) 0)) ![] = _
  rw [hm, sb_starφ, pb_star7]
  have hv : pbAlt6 ((E7.coord j).smulRight gam) (fun i => e i) = - x.1 ![E7.e j] := by
    show ContinuousAlternatingMap.alternatizeUncurryFin _ _ = _
    rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Finset.sum_eq_single j]
    · simp only [ContinuousLinearMap.smulRight_apply, E7.coord_e, if_true, one_smul, smul_eq_mul, one_mul]
      have h := sbIdx1.star_sb (rfl : 1 + 6 = 7) x.1 (Fin.removeNth j (fun i => e i))
      have e1 : o7.formHodgeStar (deg7 (rfl : 1 + 6 = 7)) x.1 (Fin.removeNth j (fun i => e i)) =
          ∑ n : Fin 7, x.1 (fun i => e (sbIdx1.t n i)) * (if n = j then -(-1 : ℝ) ^ (j : ℕ) else 0) := by
        rw [h]
        refine Finset.sum_congr rfl fun n _ => ?_
        have := sb_vol_sg (rfl : 1 + 6 = 7) (sbIdx1.t n) (fun i : Fin 6 => j.succAbove i)
        rw [show (Fin.append (fun i => e (sbIdx1.t n i)) (Fin.removeNth j (fun i => e i)) ∘ Fin.cast (rfl : 7 = 1 + 6)) =
          (Fin.append (fun i => e (sbIdx1.t n i)) (fun i : Fin 6 => e (j.succAbove i)) ∘ Fin.cast (rfl : 7 = 1 + 6)) from rfl, this,
          pb_sg1]
        split_ifs <;> simp
      rw [hgam, e1]
      have e2 : ∀ n : Fin 7, sbIdx1.t n = fun _ => n := by decide
      simp only [e2]
      rw [Finset.sum_eq_single j]
      · have : (fun _ : Fin 1 => e j) = ![E7.e j] := by funext i; fin_cases i; rfl
        simp only [if_true, this]
        simp only [Units.smul_def, zsmul_eq_mul]
        push_cast
        have h : ((-1:ℝ)^(j:ℕ)) * (-1)^(j:ℕ) = 1 := by rw [← mul_pow]; norm_num
        linear_combination (-(x.1 ![E7.e j])) * h
      · intro n _ hn; simp [hn]
      · simp
    · intro r _ hr
      simp [E7.coord_e, Ne.symm hr]
    · simp
  rw [hv]
  ring

theorem pb_basisForm (f : E7 → ℝ) (m : Fin 7) : basisForm f ![E7.e m] = f (E7.e m) := by
  unfold basisForm
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, smul_eq_mul]
  simp [E7.coord_e]

theorem pb_fst (j m : Fin 7) (x : Alt 1 × Alt 0) :
    (symDH stdPhi j x).1 ![E7.e m] =
      ∑ b : Fin 7, x.1 ![E7.e b] * ((2 * phiC m j b : ℤ) : ℝ) +
        x.2 ![] * (((if m = j then -4 else 0 : ℤ)) : ℝ) := by
  have key : (symDH stdPhi j x).1 = basisForm (fun Z => topRatio stdPhi
      (ContinuousAlternatingMap.wedge (psi0.curryLeft Z)
        (csymAlt3 ((E7.coord j).smulRight (pbOmega x))))) := by
    unfold symDH dhatComp
    simp only [atPoint, diracForm]
    refine congrArg basisForm (funext fun Z => ?_)
    try dsimp only
    have hmu := pb_mu j x
    simp only [atPoint] at hmu
    rw [hmu, pb_Theta_std]
  rw [key, pb_basisForm, pb_row]

/-- **`pcs_bridge` with `a = b = c = 1`.** -/
theorem pb_bridge (j : Fin 7) (x : Alt 1 × Alt 0) (m : Fin 8) :
    pcCoord (symDH stdPhi j x) m = (if m.val < 7 then (1 : ℝ) else 1) *
      ∑ n, (dhatSymbol j m n : ℝ) * ((if n.val < 7 then 1 else 1) * pcCoord x n) := by
  simp only [ite_self, one_mul]
  rw [Fin.sum_univ_castSucc]
  have hc : ∀ b : Fin 7, pcCoord x (Fin.castSucc b) = x.1 ![E7.e b] := by
    intro b; rw [pcCoord_apply]; simp
  have hl : pcCoord x (Fin.last 7) = x.2 ![] := by rw [pcCoord_apply]; simp
  simp only [hc, hl]
  by_cases hm : m.val < 7
  · set m' : Fin 7 := ⟨m.val, hm⟩ with hm'
    have hmm : m = Fin.castSucc m' := Fin.ext rfl
    rw [hmm]
    have h1 : pcCoord (symDH stdPhi j x) (Fin.castSucc m') = (symDH stdPhi j x).1 ![E7.e m'] := by
      rw [pcCoord_apply]; simp
    rw [h1, pb_fst]
    have hd : ∀ b : Fin 7, dhatSymbol j (Fin.castSucc m') (Fin.castSucc b) = 2 * phiC m' j b := by
      intro b; simp [dhatSymbol]
    have hd7 : dhatSymbol j (Fin.castSucc m') (Fin.last 7) = if m' = j then -4 else 0 := by
      simp [dhatSymbol, Fin.ext_iff]
    simp only [hd, hd7]
    congr 1
    · refine Finset.sum_congr rfl fun b _ => ?_
      ring
    · rw [mul_comm]
  · have hmm : m = Fin.last 7 := Fin.ext (by have := m.isLt; simp; omega)
    subst hmm
    have h1 : pcCoord (symDH stdPhi j x) (Fin.last 7) = (symDH stdPhi j x).2 ![] := by
      rw [pcCoord_apply]; simp
    rw [h1, pb_snd]
    have hd : ∀ b : Fin 7, dhatSymbol j (Fin.last 7) (Fin.castSucc b) = if b = j then -1 else 0 := by
      intro b; simp [dhatSymbol, Fin.ext_iff]
    have hd7 : dhatSymbol j (Fin.last 7) (Fin.last 7) = 0 := by simp [dhatSymbol]
    simp only [hd, hd7]
    simp [ite_mul, Finset.sum_ite_eq']

end Existence
end EinsteinSmallDiameter
