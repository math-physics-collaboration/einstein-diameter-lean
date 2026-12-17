import EinsteinSmallDiameter.Existence.SolvInstJetAuxN
import EinsteinSmallDiameter.Existence.SolvInstJetAuxN4a

/-!
# `SolvInstJet.noether_P`: pointwise algebra and assembly

Proof of the lemma on B and P (`τ₀⁻¹B_φ(Pη)/vol = τ₀⁻¹𝔞(η)`, i.e. `np_main`) from the linearised identity
`SolvJetAux.lem_identity_lin` (itself the derivative of `lem_identity_C1`), `mextDeriv_P`
(`d(Pη) = -τ₀ d(Θ'η)`) and `ι_Z(a∧b) = 0` for 4-forms (`nj_wcz_apply`).

* `np_alg_pt`, `np_alg_pt'`: the algebra on `v : Fin 7 → E7`, abstract atoms
  `-(ι_Zφ)∧d(Pη) + (ι_Zdφ)∧Pη = -τ(ι_Zη)∧dψ - (ι_Zdη)∧T₁`;
* `np_key`, `np_pt`: the same for the data of a `G2Datum`, as an equation of 7-forms and of `topRatio`s;
* `np_a_eval`: `τ₀⁻¹ • aForm` evaluated on `![z]` (recipe of `nj_nf_eval`: `unfold`, `smul_apply`, pointwise `rfl`);
* `np_main`: the `noether_P` statement. Gluing recipe (all attempts to unify a COPY of the bodies of
  `noetherForm`/`aForm` with the unfolded definitions time out: the unfolded bodies contain the auxiliary
  proof constants `basisForm._proof_1`, `diracForm._proof_1..4`): evaluate both sides on `![z]` with
  `nj_nf_eval` / `np_a_eval` and compare statement-level `topRatio`s.
-/

open scoped ContDiff Manifold
open TauCeti
namespace EinsteinSmallDiameter
namespace Existence
namespace JetNoether
open G2 E7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
/-- graded commutativity of the `(4,3)`/`(3,4)` wedge on `v : Fin 7 → E7` (abstract atoms). -/
theorem np_comm43 (a : Alt 4) (b : Alt 3) (v : Fin (4 + 3) → E7) :
    ContinuousAlternatingMap.wedge a b v = ContinuousAlternatingMap.wedge b a v := by
  have h := ContinuousAlternatingMap.wedge_comm a b v
  have h12 : ((-1 : ℝ)) ^ (4 * 3) = 1 := by norm_num
  rw [h12, one_smul] at h
  have hc : (v ∘ Fin.cast (Nat.add_comm 3 4) : Fin (3 + 4) → E7) = v := rfl
  exact h.trans (congrArg (fun u : Fin (3 + 4) → E7 => ContinuousAlternatingMap.wedge b a u) hc)

theorem np_wedge_sub_smul {k l : ℕ} (a : E7 [⋀^Fin k]→L[ℝ] ℝ) (b d : E7 [⋀^Fin l]→L[ℝ] ℝ) (c : ℝ) :
    a.wedge (b - c • d) = a.wedge b - c • a.wedge d := by
  have h : b - c • d = b + (-c) • d := by
    ext w
    simp [sub_eq_add_neg]
  rw [h, ContinuousAlternatingMap.wedge_add_right, ContinuousAlternatingMap.wedge_smul_right]
  ext w
  simp [sub_eq_add_neg]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
/-- Pointwise algebra of `noether_P` (abstract atoms): from the linearised identity and `ι_Z(a∧b) = 0`
for 4-forms, `-(ι_Zφ)∧d(Pη) + (ι_Zdφ)∧Pη = -τ(ι_Zη)∧dpsi - (ι_Zdη)∧T₁` evaluated on `v`. -/
theorem np_alg_pt (τ : ℝ) (Z : E7) (pw ew : Alt 3) (dφ dη ps T : Alt 4) (D2 dpsi : Alt 5)
    (hlin : (ContinuousAlternatingMap.wedge (ew.curryLeft Z) dpsi : Alt 7) +
      (ContinuousAlternatingMap.wedge (pw.curryLeft Z) D2 : Alt 7) +
      (ContinuousAlternatingMap.wedge (T.curryLeft Z) dφ : Alt 7) +
      (ContinuousAlternatingMap.wedge (ps.curryLeft Z) dη : Alt 7) = 0) (v : Fin 7 → E7) :
    -((ContinuousAlternatingMap.wedge (pw.curryLeft Z) ((-τ) • D2) : Alt 7) v) +
        (ContinuousAlternatingMap.wedge (dφ.curryLeft Z) (dη - τ • T) : Alt 7) v =
      -(τ * (ContinuousAlternatingMap.wedge (ew.curryLeft Z) dpsi : Alt 7) v) -
        (ContinuousAlternatingMap.wedge (dη.curryLeft Z) (dφ - τ • ps) : Alt 7) v := by
  have h1 := SolvJetAux.nj_wcz_apply dφ dη Z v
  have h2 := SolvJetAux.nj_wcz_apply dφ T Z v
  have h3 := SolvJetAux.nj_wcz_apply dη ps Z v
  have c1 := np_comm43 dφ (dη.curryLeft Z) v
  have c2 := np_comm43 dφ (T.curryLeft Z) v
  have c3 := np_comm43 dη (ps.curryLeft Z) v
  have hl := congrArg (fun F : Alt (2 + 5) => F v) hlin
  simp only [ContinuousAlternatingMap.add_apply] at hl
  have hl0 : (0 : Alt (2 + 5)) v = 0 := rfl
  rw [hl0] at hl
  have e1 : (ContinuousAlternatingMap.wedge (pw.curryLeft Z) ((-τ) • D2) : Alt 7) v =
      (-τ) * (ContinuousAlternatingMap.wedge (pw.curryLeft Z) D2 : Alt 7) v := by
    rw [ContinuousAlternatingMap.wedge_smul_right]; rfl
  have e2 := np_wedge_sub_smul (dφ.curryLeft Z) dη T τ
  have e3 := np_wedge_sub_smul (dη.curryLeft Z) dφ ps τ
  rw [e1, e2, e3, ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply]
  simp only [smul_eq_mul]
  have hA : (((dφ.curryLeft Z).wedge dη)) v = -(((dη.curryLeft Z).wedge dφ) v) := by linarith
  have hB : (((dφ.curryLeft Z).wedge T)) v = -(((T.curryLeft Z).wedge dφ) v) := by linarith
  have hC : (((dη.curryLeft Z).wedge ps)) v = -(((ps.curryLeft Z).wedge dη) v) := by linarith
  rw [hA, hB, hC]
  have hl' := congrArg (fun x : ℝ => τ * x) hl
  simp only [mul_zero, mul_add] at hl'
  linarith


set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem np_alg_pt' (τ : ℝ) (Z : E7) (pw ew : Alt 3) (dφ dη ps T Pη T1 : Alt 4) (D2 dpsi dpsiP P5 : Alt 5)
    (hdpsi : dpsiP = dpsi) (hP5 : P5 = (-τ) • D2) (hP : Pη = dη - τ • T) (hT1 : T1 = dφ - τ • ps)
    (hlin : (ContinuousAlternatingMap.wedge (ew.curryLeft Z) dpsi : Alt 7) +
      (ContinuousAlternatingMap.wedge (pw.curryLeft Z) D2 : Alt 7) +
      (ContinuousAlternatingMap.wedge (T.curryLeft Z) dφ : Alt 7) +
      (ContinuousAlternatingMap.wedge (ps.curryLeft Z) dη : Alt 7) = 0) (v : Fin 7 → E7) :
    -((ContinuousAlternatingMap.wedge (pw.curryLeft Z) P5 : Alt 7) v) +
        (ContinuousAlternatingMap.wedge (dφ.curryLeft Z) Pη : Alt 7) v =
      -(τ * (ContinuousAlternatingMap.wedge (ew.curryLeft Z) dpsiP : Alt 7) v) -
        (ContinuousAlternatingMap.wedge (dη.curryLeft Z) T1 : Alt 7) v := by
  subst dpsiP P5 Pη T1
  exact np_alg_pt τ Z pw ew dφ dη ps T D2 dpsi hlin v

local notation "𝓘₇" => 𝓘(ℝ, E7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem np_key (D : G2Datum) (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (hη : TauCeti.IsSmoothForm 𝓘₇ ∞ η)
    (x : D.M) (Z : E7) :
    (@id (Alt 7) (-(ContinuousAlternatingMap.wedge ((atPoint (k := 3) D.φ x).curryLeft Z)
          (atPoint (k := 5) (TauCeti.mextDeriv (D.P η)) x) : Alt 7) +
        (ContinuousAlternatingMap.wedge ((atPoint (k := 4) (TauCeti.mextDeriv D.φ) x).curryLeft Z)
          (atPoint (k := 4) (D.P η) x) : Alt 7))) =
      (@id (Alt 7) (-(D.τ₀ • ContinuousAlternatingMap.wedge ((atPoint (k := 3) η x).curryLeft Z)
          (atPoint (k := 5) (TauCeti.mextDeriv D.ψ) x) : Alt 7) -
        (ContinuousAlternatingMap.wedge ((atPoint (k := 4) (TauCeti.mextDeriv η) x).curryLeft Z)
          (D.T₁ x) : Alt 7))) := by
  have hD5 := SolvJetAux.mextDeriv_P D η hη x
  have hlin := SolvJetAux.lem_identity_lin D η hη x Z
  ext v
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.smul_apply, id]
  have hdpsi : atPoint (k := 5) (TauCeti.mextDeriv D.ψ) x =
      atPoint (k := 5) (TauCeti.mextDeriv (fun y => (Theta (atPoint (k := 3) D.φ y) : Alt 4))) x := rfl
  have hP : atPoint (k := 4) (D.P η) x = atPoint (k := 4) (TauCeti.mextDeriv η) x -
      D.τ₀ • fderiv ℝ Theta (atPoint (k := 3) D.φ x) (atPoint (k := 3) η x) := rfl
  have hT1 : D.T₁ x = atPoint (k := 4) (TauCeti.mextDeriv D.φ) x -
      D.τ₀ • Theta (atPoint (k := 3) D.φ x) := rfl
  exact np_alg_pt' D.τ₀ Z (atPoint (k := 3) D.φ x) (η x) (atPoint (k := 4) (TauCeti.mextDeriv D.φ) x)
    (atPoint (k := 4) (TauCeti.mextDeriv η) x) (Theta (atPoint (k := 3) D.φ x))
    (fderiv ℝ Theta (atPoint (k := 3) D.φ x) (atPoint (k := 3) η x))
    (atPoint (k := 4) (D.P η) x) (D.T₁ x)
    (atPoint (k := 5) (TauCeti.mextDeriv
      (fun y => (fderiv ℝ Theta (atPoint (k := 3) D.φ y) (atPoint (k := 3) η y) : Alt 4))) x)
    (atPoint (k := 5) (TauCeti.mextDeriv (fun y => (Theta (atPoint (k := 3) D.φ y) : Alt 4))) x)
    (atPoint (k := 5) (TauCeti.mextDeriv D.ψ) x) (atPoint (k := 5) (TauCeti.mextDeriv (D.P η)) x)
    hdpsi hD5 hP hT1 hlin v
theorem np_topRatio_eq (w : Alt 3) (X Y : Alt 7) (h : X = Y) : topRatio w X = topRatio w Y := by
  subst h; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem np_pt (D : G2Datum) (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (hη : TauCeti.IsSmoothForm 𝓘₇ ∞ η) (x : D.M) (z : E7) :
    topRatio (atPoint (k := 3) D.φ x)
      (-(ContinuousAlternatingMap.wedge ((atPoint (k := 3) D.φ x).curryLeft z)
          (atPoint (k := 5) (TauCeti.mextDeriv (D.P η)) x) : Alt 7) +
        (ContinuousAlternatingMap.wedge ((atPoint (k := 4) (TauCeti.mextDeriv D.φ) x).curryLeft z)
          (atPoint (k := 4) (D.P η) x) : Alt 7)) =
      topRatio (atPoint (k := 3) D.φ x)
        (-(D.τ₀ • ContinuousAlternatingMap.wedge ((atPoint (k := 3) η x).curryLeft z)
          (atPoint (k := 5) (TauCeti.mextDeriv D.ψ) x) : Alt 7) -
        (ContinuousAlternatingMap.wedge ((atPoint (k := 4) (TauCeti.mextDeriv η) x).curryLeft z)
          (D.T₁ x) : Alt 7)) :=
  np_topRatio_eq _ _ _ (np_key D η hη x z)

theorem np_lin_add2 (w : Alt 3) (c : ℝ) (X Y X1 X2 Y1 Y2 : Alt 7) (hX : X = X1 + X2) (hY : Y = Y1 + Y2) :
    topRatio w (-(c • X) - Y) = topRatio w (-(c • X1) - Y1) + topRatio w (-(c • X2) - Y2) := by
  subst hX hY
  unfold topRatio
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply, smul_eq_mul]
  ring

theorem np_lin_smul2 (w : Alt 3) (c r : ℝ) (X Y X1 Y1 : Alt 7) (hX : X = r • X1) (hY : Y = r • Y1) :
    topRatio w (-(c • X) - Y) = r * topRatio w (-(c • X1) - Y1) := by
  subst hX hY
  unfold topRatio
  simp only [ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.sub_apply, smul_eq_mul]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem np_F2_add (w : Alt 3) (c : ℝ) (a : Alt 3) (da : Alt 5) (e : Alt 4) (f : Alt 4) (x y : E7) :
    topRatio w (-(c • ContinuousAlternatingMap.wedge (a.curryLeft (x + y)) da : Alt 7) -
        (ContinuousAlternatingMap.wedge (e.curryLeft (x + y)) f : Alt 7)) =
      topRatio w (-(c • ContinuousAlternatingMap.wedge (a.curryLeft x) da : Alt 7) -
        (ContinuousAlternatingMap.wedge (e.curryLeft x) f : Alt 7)) +
      topRatio w (-(c • ContinuousAlternatingMap.wedge (a.curryLeft y) da : Alt 7) -
        (ContinuousAlternatingMap.wedge (e.curryLeft y) f : Alt 7)) :=
  np_lin_add2 w c _ _ _ _ _ _
    (by rw [map_add, ContinuousAlternatingMap.wedge_add_left])
    (by rw [map_add, ContinuousAlternatingMap.wedge_add_left])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem np_F2_smul (w : Alt 3) (c : ℝ) (a : Alt 3) (da : Alt 5) (e : Alt 4) (f : Alt 4) (r : ℝ) (x : E7) :
    topRatio w (-(c • ContinuousAlternatingMap.wedge (a.curryLeft (r • x)) da : Alt 7) -
        (ContinuousAlternatingMap.wedge (e.curryLeft (r • x)) f : Alt 7)) =
      r * topRatio w (-(c • ContinuousAlternatingMap.wedge (a.curryLeft x) da : Alt 7) -
        (ContinuousAlternatingMap.wedge (e.curryLeft x) f : Alt 7)) :=
  np_lin_smul2 w c r _ _ _ _
    (by rw [map_smul, ContinuousAlternatingMap.wedge_smul_left])
    (by rw [map_smul, ContinuousAlternatingMap.wedge_smul_left])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem np_basis_apply2 (w : Alt 3) (τ : ℝ) (a : Alt 3) (da : Alt 5) (e : Alt 4) (f : Alt 4) (z : E7) :
    (τ⁻¹ • basisForm fun Z => topRatio w
      (-(τ • ContinuousAlternatingMap.wedge (a.curryLeft Z) da : Alt 7) -
        (ContinuousAlternatingMap.wedge (e.curryLeft Z) f : Alt 7))) ![z] =
      τ⁻¹ * topRatio w (-(τ • ContinuousAlternatingMap.wedge (a.curryLeft z) da : Alt 7) -
        (ContinuousAlternatingMap.wedge (e.curryLeft z) f : Alt 7)) := by
  have h := sdo_basisForm_apply (fun Z => topRatio w
      (-(τ • ContinuousAlternatingMap.wedge (a.curryLeft Z) da : Alt 7) -
        (ContinuousAlternatingMap.wedge (e.curryLeft Z) f : Alt 7)))
    (np_F2_add w τ a da e f) (np_F2_smul w τ a da e f) ![z]
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  exact congrArg (fun r => τ⁻¹ * r) h


set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
/-- evaluation of `τ₀⁻¹ • aForm` on `![z]` (same recipe as `nj_nf_eval`). -/
theorem np_a_eval (D : G2Datum) (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (x : D.M) (z : E7) :
    ((D.τ₀⁻¹ • aForm D η) x) ![z] =
      D.τ₀⁻¹ * topRatio (atPoint (k := 3) D.φ x)
        (-(D.τ₀ • ContinuousAlternatingMap.wedge ((atPoint (k := 3) η x).curryLeft z)
          (atPoint (k := 5) (TauCeti.mextDeriv D.ψ) x) : Alt 7) -
        (ContinuousAlternatingMap.wedge ((atPoint (k := 4) (TauCeti.mextDeriv η) x).curryLeft z)
          (D.T₁ x) : Alt 7)) := by
  have h := np_basis_apply2 (atPoint (k := 3) D.φ x) D.τ₀ (atPoint (k := 3) η x)
    (atPoint (k := 5) (TauCeti.mextDeriv D.ψ) x) (atPoint (k := 4) (TauCeti.mextDeriv η) x) (D.T₁ x) z
  unfold aForm
  refine (ContinuousAlternatingMap.smul_apply _ _ _).trans ?_
  refine (smul_eq_mul _ _).trans ?_
  have h2 := h
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at h2
  refine Eq.trans ?_ h2
  refine congrArg (fun r => D.τ₀⁻¹ * r) ?_
  refine congrArg (fun F : E7 → ℝ => (basisForm F : Alt 1) ![z]) (funext fun Z => ?_)
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem np_main (D : G2Datum) (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (hη : TauCeti.IsSmoothForm 𝓘₇ ∞ η) :
    noetherForm D.φ D.τ₀ (D.P η) (TauCeti.mextDeriv (D.P η)) = D.τ₀⁻¹ • aForm D η := by
  funext x
  refine ContinuousAlternatingMap.ext fun w => ?_
  have hw : w = ![w 0] := by
    funext i
    fin_cases i
    rfl
  have hL := SolvJetAux.nj_nf_eval D.φ D.τ₀ (D.P η) (TauCeti.mextDeriv (D.P η)) x (w 0)
  have hR := np_a_eval D η x (w 0)
  have hm := congrArg (fun r => D.τ₀⁻¹ * r) (np_pt D η hη x (w 0))
  have key : (noetherForm D.φ D.τ₀ (D.P η) (TauCeti.mextDeriv (D.P η)) x) ![w 0] =
      ((D.τ₀⁻¹ • aForm D η) x) ![w 0] := hL.trans (hm.trans hR.symm)
  rw [hw]
  exact key

end JetNoether
end Existence
end EinsteinSmallDiameter
