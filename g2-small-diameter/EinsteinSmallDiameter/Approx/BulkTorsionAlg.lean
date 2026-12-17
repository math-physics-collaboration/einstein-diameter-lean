import EinsteinSmallDiameter.Approx.BulkTorsionDefs
import EinsteinSmallDiameter.Existence.CorePhiNAlgebra

/-!
# Standard-frame algebra for `bt_identity`

Evaluation of the standard forms on `ℝ⁷` (`e1s … e4s`, `w22`, `w13`), bilinearity of the wedges, and the exact
algebraic identity `bt_std_algebra` behind the bulk torsion proposition: for the coframe components `F = F₀ + β − Σ⋆^F_⊥dh_F`,
`dJ₀ = 2m̃ReΩ₀`, `dV_F = −2m̃e²³⁴⁵`, `dc_F = Σ_{F'≠F}dh_{F'}`, `dθ = F`, one has
`dφ(c) − τ₀Θ = β∧J₀ + Σ(dh_F)_∥∧χ_F + m̃𝒜(c)` (`τ₀ = −2m̃`).
-/

open scoped ContDiff Manifold
open Filter

namespace EinsteinSmallDiameter
namespace Approx
namespace BulkTorsion

open Construction Existence Nil Curv

theorem bt_e2s_ev (a b : Fin 7) (v : Fin 2 → E7) :
    e2s a b v = E7.coord a (v 0) * E7.coord b (v 1) - E7.coord a (v 1) * E7.coord b (v 0) := by
  simp [e2s, elemForm, coordTuple, Matrix.det_fin_two, AlternatingMap.compLinearMap_apply]
  ring

theorem bt_e3s_ev (a b c : Fin 7) (v : Fin 3 → E7) :
    e3s a b c v =
      E7.coord a (v 0) * E7.coord b (v 1) * E7.coord c (v 2) - E7.coord a (v 0) * E7.coord c (v 1) * E7.coord b (v 2)
      - E7.coord b (v 0) * E7.coord a (v 1) * E7.coord c (v 2) + E7.coord b (v 0) * E7.coord c (v 1) * E7.coord a (v 2)
      + E7.coord c (v 0) * E7.coord a (v 1) * E7.coord b (v 2) - E7.coord c (v 0) * E7.coord b (v 1) * E7.coord a (v 2) :=
  elemForm_apply3 a b c v

theorem bt_e1s_ev (a : Fin 7) (v : Fin 1 → E7) : e1s a v = E7.coord a (v 0) := by
  simp [e1s, elemForm, coordTuple, Matrix.det_unique]

theorem bt_w22_ev (u u' : Alt 2) (v : Fin 4 → E7) :
    w22 u u' v = u ![v 0, v 1] * u' ![v 2, v 3] - u ![v 0, v 2] * u' ![v 1, v 3]
      + u ![v 0, v 3] * u' ![v 1, v 2] + u ![v 1, v 2] * u' ![v 0, v 3]
      - u ![v 1, v 3] * u' ![v 0, v 2] + u ![v 2, v 3] * u' ![v 0, v 1] := by
  unfold w22
  rw [ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.pairedWedge_apply]
  have h1 : ∀ σ : Equiv.Perm (Fin (2 + 2)), (fun i : Fin 2 => v (σ (Fin.castAdd 2 i))) = ![v (σ 0), v (σ 1)] := by
    intro σ; funext i; fin_cases i <;> rfl
  have h2 : ∀ σ : Equiv.Perm (Fin (2 + 2)), (fun j : Fin 2 => v (σ (Fin.natAdd 2 j))) = ![v (σ 2), v (σ 3)] := by
    intro σ; funext j; fin_cases j <;> rfl
  simp only [h1, h2, ContinuousLinearMap.mul_apply', Units.smul_def]
  have := sum_perm4 (fun i j k l => u ![v i, v j] * u' ![v k, v l])
  rw [this]
  have s01 := alt2_swap u (v 0) (v 1)
  have s02 := alt2_swap u (v 0) (v 2)
  have s03 := alt2_swap u (v 0) (v 3)
  have s12 := alt2_swap u (v 1) (v 2)
  have s13 := alt2_swap u (v 1) (v 3)
  have s23 := alt2_swap u (v 2) (v 3)
  have t01 := alt2_swap u' (v 0) (v 1)
  have t02 := alt2_swap u' (v 0) (v 2)
  have t03 := alt2_swap u' (v 0) (v 3)
  have t12 := alt2_swap u' (v 1) (v 2)
  have t13 := alt2_swap u' (v 1) (v 3)
  have t23 := alt2_swap u' (v 2) (v 3)
  simp only [Nat.factorial, smul_eq_mul]
  rw [s01, s02, s03, s12, s13, s23, t01, t02, t03, t12, t13, t23]
  norm_num
  ring

theorem bt_w13_e3s_ev (a : Alt 1) (b c d : Fin 7) (v : Fin 4 → E7) :
    w13 a (e3s b c d) v = a ![v 0] * e3s b c d ![v 1, v 2, v 3] - a ![v 1] * e3s b c d ![v 0, v 2, v 3]
      + a ![v 2] * e3s b c d ![v 0, v 1, v 3] - a ![v 3] * e3s b c d ![v 0, v 1, v 2] := by
  unfold w13
  rw [ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.pairedWedge_apply]
  have h1 : ∀ σ : Equiv.Perm (Fin (1 + 3)), (fun i : Fin 1 => v (σ (Fin.castAdd 3 i))) = ![v (σ 0)] := by
    intro σ; funext i; fin_cases i; rfl
  have h2 : ∀ σ : Equiv.Perm (Fin (1 + 3)), (fun j : Fin 3 => v (σ (Fin.natAdd 1 j))) = ![v (σ 1), v (σ 2), v (σ 3)] := by
    intro σ; funext j; fin_cases j <;> rfl
  simp only [h1, h2, ContinuousLinearMap.mul_apply', Units.smul_def]
  have := sum_perm4 (fun i j k l => a ![v i] * e3s b c d ![v j, v k, v l])
  rw [this]
  simp only [Nat.factorial, smul_eq_mul, bt_e3s_ev]
  simp
  ring

theorem bt_e4s_ev (a b c d : Fin 7) (v : Fin 4 → E7) :
    e4s a b c d v =
      E7.coord a (v 0) * (E7.coord b (v 1) * (E7.coord c (v 2) * E7.coord d (v 3) - E7.coord c (v 3) * E7.coord d (v 2))
          - E7.coord c (v 1) * (E7.coord b (v 2) * E7.coord d (v 3) - E7.coord b (v 3) * E7.coord d (v 2))
          + E7.coord d (v 1) * (E7.coord b (v 2) * E7.coord c (v 3) - E7.coord b (v 3) * E7.coord c (v 2)))
      - E7.coord b (v 0) * (E7.coord a (v 1) * (E7.coord c (v 2) * E7.coord d (v 3) - E7.coord c (v 3) * E7.coord d (v 2))
          - E7.coord c (v 1) * (E7.coord a (v 2) * E7.coord d (v 3) - E7.coord a (v 3) * E7.coord d (v 2))
          + E7.coord d (v 1) * (E7.coord a (v 2) * E7.coord c (v 3) - E7.coord a (v 3) * E7.coord c (v 2)))
      + E7.coord c (v 0) * (E7.coord a (v 1) * (E7.coord b (v 2) * E7.coord d (v 3) - E7.coord b (v 3) * E7.coord d (v 2))
          - E7.coord b (v 1) * (E7.coord a (v 2) * E7.coord d (v 3) - E7.coord a (v 3) * E7.coord d (v 2))
          + E7.coord d (v 1) * (E7.coord a (v 2) * E7.coord b (v 3) - E7.coord a (v 3) * E7.coord b (v 2)))
      - E7.coord d (v 0) * (E7.coord a (v 1) * (E7.coord b (v 2) * E7.coord c (v 3) - E7.coord b (v 3) * E7.coord c (v 2))
          - E7.coord b (v 1) * (E7.coord a (v 2) * E7.coord c (v 3) - E7.coord a (v 3) * E7.coord c (v 2))
          + E7.coord c (v 1) * (E7.coord a (v 2) * E7.coord b (v 3) - E7.coord a (v 3) * E7.coord b (v 2))) := by
  rw [e4s, elemForm_apply4, det4]
  ring

theorem bt_w22_e2s (a b c d : Fin 7) : w22 (e2s a b) (e2s c d) = e4s a b c d := by
  ext v
  rw [bt_w22_ev, bt_e4s_ev]
  simp [bt_e2s_ev]
  ring

theorem bt_w13_e1s (a b c d : Fin 7) : w13 (e1s a) (e3s b c d) = e4s a b c d := by
  ext v
  rw [bt_w13_e3s_ev, bt_e4s_ev]
  simp [bt_e3s_ev, bt_e1s_ev]
  ring

/-! ### Bilinearity -/
theorem bt_w22_add_left (x y z : Alt 2) : w22 (x + y) z = w22 x z + w22 y z :=
  ContinuousAlternatingMap.wedge_add_left _ _ _
theorem bt_w22_add_right (x y z : Alt 2) : w22 x (y + z) = w22 x y + w22 x z :=
  ContinuousAlternatingMap.wedge_add_right _ _ _
theorem bt_w22_smul_left (c : ℝ) (x z : Alt 2) : w22 (c • x) z = c • w22 x z :=
  ContinuousAlternatingMap.wedge_smul_left _ _ _
theorem bt_w22_smul_right (c : ℝ) (x z : Alt 2) : w22 x (c • z) = c • w22 x z :=
  ContinuousAlternatingMap.wedge_smul_right _ _ _
theorem bt_w22_neg_left (x z : Alt 2) : w22 (-x) z = - w22 x z := by
  have h := bt_w22_add_left x (-x) z
  rw [add_neg_cancel, w22, ContinuousAlternatingMap.wedge_zero_left] at h
  exact eq_neg_of_add_eq_zero_right h.symm
theorem bt_w22_neg_right (x z : Alt 2) : w22 x (-z) = - w22 x z := by
  have h := bt_w22_add_right x z (-z)
  rw [add_neg_cancel, w22, ContinuousAlternatingMap.wedge_zero_right] at h
  exact eq_neg_of_add_eq_zero_right h.symm
theorem bt_w22_sub_left (x y z : Alt 2) : w22 (x - y) z = w22 x z - w22 y z := by
  rw [sub_eq_add_neg, bt_w22_add_left, bt_w22_neg_left, ← sub_eq_add_neg]
theorem bt_w22_sub_right (x y z : Alt 2) : w22 x (y - z) = w22 x y - w22 x z := by
  rw [sub_eq_add_neg, bt_w22_add_right, bt_w22_neg_right, ← sub_eq_add_neg]
theorem bt_w13_add_left (x y : Alt 1) (z : Alt 3) : w13 (x + y) z = w13 x z + w13 y z :=
  ContinuousAlternatingMap.wedge_add_left _ _ _
theorem bt_w13_add_right (x : Alt 1) (y z : Alt 3) : w13 x (y + z) = w13 x y + w13 x z :=
  ContinuousAlternatingMap.wedge_add_right _ _ _
theorem bt_w13_smul_left (c : ℝ) (x : Alt 1) (z : Alt 3) : w13 (c • x) z = c • w13 x z :=
  ContinuousAlternatingMap.wedge_smul_left _ _ _
theorem bt_w13_smul_right (c : ℝ) (x : Alt 1) (z : Alt 3) : w13 x (c • z) = c • w13 x z :=
  ContinuousAlternatingMap.wedge_smul_right _ _ _
theorem bt_w13_neg_left (x : Alt 1) (z : Alt 3) : w13 (-x) z = - w13 x z := by
  have h := bt_w13_add_left x (-x) z
  rw [add_neg_cancel, w13, ContinuousAlternatingMap.wedge_zero_left] at h
  exact eq_neg_of_add_eq_zero_right h.symm
theorem bt_w13_neg_right (x : Alt 1) (z : Alt 3) : w13 x (-z) = - w13 x z := by
  have h := bt_w13_add_right x z (-z)
  rw [add_neg_cancel, w13, ContinuousAlternatingMap.wedge_zero_right] at h
  exact eq_neg_of_add_eq_zero_right h.symm
theorem bt_w13_sub_left (x y : Alt 1) (z : Alt 3) : w13 (x - y) z = w13 x z - w13 y z := by
  rw [sub_eq_add_neg, bt_w13_add_left, bt_w13_neg_left, ← sub_eq_add_neg]
theorem bt_w13_sub_right (x : Alt 1) (y z : Alt 3) : w13 x (y - z) = w13 x y - w13 x z := by
  rw [sub_eq_add_neg, bt_w13_add_right, bt_w13_neg_right, ← sub_eq_add_neg]

/-! ### Standard-frame data -/

/-- `ReΩ₀ = e⁴⁵⁶ + e²³⁶ − e¹²⁵ − e¹³⁴` (standard frame). -/
noncomputable def ReOs : Alt 3 := e3s 4 5 6 + e3s 2 3 6 - e3s 1 2 5 - e3s 1 3 4

/-- `F₀ = m̃(5e¹⁶ − 3e²⁴ + 3e³⁵)` (standard frame). -/
noncomputable def F0s (m : ℝ) : Alt 2 := m • ((5 : ℝ) • e2s 1 6 - (3 : ℝ) • e2s 2 4 + (3 : ℝ) • e2s 3 5)

/-- `⋆^F_⊥` of the covector with frame components `u`, in the standard frame (`starPerpF`). -/
noncomputable def starS (F : Fin 4) (u : Fin 6 → ℝ) : Alt 2 :=
  sgF F • (u (trI F 0) • e2s (trI F 1).succ (trI F 2).succ + u (trI F 1) • e2s (trI F 2).succ (trI F 0).succ +
    u (trI F 2) • e2s (trI F 0).succ (trI F 1).succ)

/-- transverse part of the covector with frame components `u` -/
noncomputable def perpS (F : Fin 4) (u : Fin 6 → ℝ) : Alt 1 := ∑ j : Fin 3, u (trI F j) • e1s (trI F j).succ

/-- parallel part (`parStd`) -/
noncomputable def parS (F : Fin 4) (u : Fin 6 → ℝ) : Alt 1 := ∑ j : Fin 3, u (plI F j) • e1s (plI F j).succ

/-- the whole covector with frame components `u` -/
noncomputable def dhS (u : Fin 6 → ℝ) : Alt 1 := ∑ a : Fin 6, u a • e1s a.succ

theorem bt_stdPsi_e4s : stdPsi = e4s 2 3 4 5 - e4s 1 3 5 6 + e4s 1 2 4 6 + e4s 0 4 5 6 + e4s 0 2 3 6 - e4s 0 1 2 5 -
    e4s 0 1 3 4 := rfl

theorem bt_n1 (m : ℝ) : w22 (F0s m) J0s - w13 (e1s 0) ((2 * m) • ReOs) + (-(8 * m)) • e4s 2 3 4 5 =
    (-(2 * m)) • stdPsi := by
  unfold F0s J0s ReOs
  simp only [bt_w22_add_left, bt_w22_sub_left, bt_w22_smul_left, bt_w22_neg_right, bt_w22_add_right,
    bt_w22_sub_right, bt_w22_smul_right, bt_w13_add_right, bt_w13_sub_right, bt_w13_smul_right,
    bt_w22_e2s, bt_w13_e1s, bt_stdPsi_e4s]
  ext v
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.neg_apply, smul_eq_mul, bt_e4s_ev]
  ring

theorem bt_chis_eq (F : Fin 4) : chis F = (∑ F', Vs F') - Vs F := by
  unfold chis
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ F)]

theorem bt_n2 (F : Fin 4) (u : Fin 6 → ℝ) : w22 (starS F u) J0s = w13 (perpS F u) (chis F) := by
  rw [bt_chis_eq]
  fin_cases F <;>
  · simp only [starS, perpS, J0s, Vs, Fin.sum_univ_four, Fin.sum_univ_three, trI, sgF, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc]
    simp only [bt_w22_add_left, bt_w22_sub_left, bt_w22_smul_left, bt_w22_neg_right, bt_w22_add_right,
      bt_w22_sub_right, bt_w13_add_right, bt_w13_sub_right, bt_w13_smul_left, bt_w13_add_left,
      bt_w22_e2s, bt_w13_e1s, bt_w13_neg_left]
    ext v
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.neg_apply, smul_eq_mul, bt_e4s_ev]
    ring

theorem bt_n3 (F : Fin 4) (u : Fin 6 → ℝ) : dhS u = parS F u + perpS F u := by
  fin_cases F <;>
  · simp only [dhS, parS, perpS, trI, plI, Fin.sum_univ_six, Fin.sum_univ_three, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc]
    abel

theorem bt_rearr (a : Fin 4 → Alt 1) :
    ∑ F : Fin 4, w13 (∑ F' ∈ Finset.univ.erase F, a F') (Vs F) = ∑ F : Fin 4, w13 (a F) (chis F) := by
  have h1 : ∀ F : Fin 4, ∑ F' ∈ Finset.univ.erase F, a F' = (∑ F', a F') - a F := fun F =>
    Finset.sum_erase_eq_sub (Finset.mem_univ F)
  simp only [h1, bt_chis_eq, Fin.sum_univ_four, bt_w13_add_left, bt_w13_sub_left, bt_w13_add_right,
    bt_w13_sub_right]
  abel

theorem bt_std_algebra (m : ℝ) (b : Alt 2) (u : Fin 4 → Fin 6 → ℝ) (cc : Fin 4 → ℝ) (T : Alt 4) :
    w22 (F0s m + b - ∑ F, starS F (u F)) J0s - w13 (e1s 0) ((2 * m) • ReOs)
      + ∑ F, w13 (∑ F' ∈ Finset.univ.erase F, dhS (u F')) (Vs F)
      + ∑ F, (cc F * (-(2 * m))) • e4s 2 3 4 5 - (-(2 * m)) • T
    = w22 b J0s + ∑ F, w13 (parS F (u F)) (chis F)
      + m • ((2 : ℝ) • (T - stdPsi) - ((2 : ℝ) * ∑ F, (cc F - 1)) • e4s 2 3 4 5) := by
  have n1 := bt_n1 m
  rw [bt_w13_smul_right] at n1
  rw [bt_rearr (fun F => dhS (u F))]
  have n3 : ∀ F, w13 (dhS (u F)) (chis F) = w13 (parS F (u F)) (chis F) + w13 (perpS F (u F)) (chis F) := by
    intro F; rw [bt_n3 F (u F), bt_w13_add_left]
  have n2' : ∑ F, w22 (starS F (u F)) J0s = ∑ F, w13 (perpS F (u F)) (chis F) :=
    Finset.sum_congr rfl (fun F _ => bt_n2 F (u F))
  simp only [Fin.sum_univ_four] at n2'
  simp only [n3, bt_w22_sub_left, bt_w22_add_left, bt_w13_smul_right, Fin.sum_univ_four]
  linear_combination (norm := module) n1 - n2'
end BulkTorsion
end Approx
end EinsteinSmallDiameter
