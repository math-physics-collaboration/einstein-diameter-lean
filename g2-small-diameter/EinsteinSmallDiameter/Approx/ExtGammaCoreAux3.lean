import EinsteinSmallDiameter.Approx.ExtGammaDefsU
import EinsteinSmallDiameter.Approx.ExtGammaDefs
import EinsteinSmallDiameter.Approx.Phi1RefReadingEnd15
import EinsteinSmallDiameter.Approx.ShellSplitAux4
import EinsteinSmallDiameter.Approx.ExtGammaCoreAux2
import EinsteinSmallDiameter.Approx.ExtGammaLeavesAux5
import EinsteinSmallDiameter.Approx.ExtGammaLeavesAux2
import EinsteinSmallDiameter.Approx.CoreCorrectionAuxB2
import EinsteinSmallDiameter.Construction.NearPlaneDoubledAux1

/-!
# X3: invariance of `Γ_W` on the region `{g_s|z|² < 3r₁/2}` (lemmas `endGammaW_Q8'`, `endGammaW_core'`)

Route: the deck maps `z ↦ iz`, `z ↦ Jz` and the lifts `(n,z) ↦ (coreN g n, L z)` of `coreGroup` are `LAdm`issible
(`xh(Lz) = diag(a,b,c)·xh z`, `θ_{Lz}∘L = abc·θ_z`); then `ξ_j^♭`, `W_j^TN`, `ι_{ξ_a}W_b` pull back with explicit signs
(`xiFlat_pb`, `WTN_pb`, `IW_pb`: only `dx_Xz`, `theta_Xz` and the equivariance are used, never `Xz (Lz)`), `β_j`, `β_Ψ`, `φ_prod^TN`
and `γ_A` are invariant (`endBeta_pb`, `endBetaPsi_pb`, `endPhiTN_pb`, `endGammaA_pb`), the basic part by `basicPull_invOn`
and `endRadialK_inv'_X1`.  Main results: `X3b.endGammaW_Q8'_X3`, `X3b.endGammaW_core'_X3`.
-/

open scoped ContDiff Manifold ENNReal ComplexConjugate
namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil AHEndModel Models
open EndDefs
open ShellWT
open Construction.PrequantumCert

namespace X3b

theorem diff_xh (k : Fin 3) : Differentiable ℝ (fun z : C2 => xh z k) := by
  unfold xh
  fin_cases k <;> simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> fun_prop

/-- admissible linear map of `ℂ²` -/
structure LAdm (L : C2 →L[ℝ] C2) (a b c : ℝ) : Prop where
  sq : ∀ z, sqNorm (L z) = sqNorm z
  xhE : ∀ z, xh (L z) = ![a * xh z 0, b * xh z 1, c * xh z 2]
  th : ∀ z, (thetaCLM (L z)).comp L = (a * b * c) • thetaCLM z
  ha : a = 1 ∨ a = -1
  hb : b = 1 ∨ b = -1
  hc : c = 1 ∨ c = -1

/-- the signs as a function on `Fin 3` -/
def rh (a b c : ℝ) : Fin 3 → ℝ := ![a, b, c]

theorem LAdm.dx {L a b c} (h : LAdm L a b c) (k : Fin 3) (z : C2) :
    (dx k (L z)).comp L = (rh a b c k) • dx k z := by
  have e : (fun z : C2 => xh z k) ∘ L = fun z => rh a b c k * xh z k := by
    funext z; simp only [Function.comp]; rw [h.xhE z]; fin_cases k <;> simp [rh]
  have h1 : fderiv ℝ ((fun z => xh z k) ∘ L) z = (fderiv ℝ (fun z => xh z k) (L z)).comp (fderiv ℝ L z) :=
    fderiv_comp z ((diff_xh k) (L z)) L.differentiableAt
  rw [e, fderiv_const_mul ((diff_xh k) z), ContinuousLinearMap.fderiv] at h1
  unfold AHEndModel.dx
  rw [← h1]

theorem LAdm.rotc {L a b c} (h : LAdm L a b c) (j i : Fin 3) (z : C2) :
    Phi1RR2.rotc j i (xh (L z)) = (a * b * c) * rh a b c j * rh a b c i * Phi1RR2.rotc j i (xh z) := by
  rw [h.xhE z]
  rcases h.ha with rfl | rfl <;> rcases h.hb with rfl | rfl <;> rcases h.hc with rfl | rfl <;>
    fin_cases j <;> fin_cases i <;> simp [Phi1RR2.rotc, rh]

theorem LAdm.xhj {L a b c} (h : LAdm L a b c) (j : Fin 3) (z : C2) :
    xh (L z) j = rh a b c j * xh z j := by
  rw [h.xhE z]; fin_cases j <;> simp [rh]

theorem LAdm.sq_rh {a b c : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) (j : Fin 3) :
    rh a b c j * rh a b c j = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> fin_cases j <;> simp [rh]

theorem LAdm.prod_rh {a b c : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) (j : Fin 3) :
    rh a b c (j + 1) * rh a b c (j + 2) = (a * b * c) * rh a b c j := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> fin_cases j <;> simp [rh]

/-- pull-back matrix: `A'` on the `n` factor, `L` on `z`. -/
noncomputable def Dm (A' : E3 →L[ℝ] E3) (L : C2 →L[ℝ] C2) : W →L[ℝ] W :=
  (A'.comp (ContinuousLinearMap.fst ℝ E3 C2)).prod (L.comp (ContinuousLinearMap.snd ℝ E3 C2))

theorem Dm_apply (A' : E3 →L[ℝ] E3) (L : C2 →L[ℝ] C2) (w : W) : Dm A' L w = (A' w.1, L w.2) := rfl

theorem sndForm_pb (A' : E3 →L[ℝ] E3) (L : C2 →L[ℝ] C2) (f : C2 →L[ℝ] ℝ) :
    (sndForm f).compContinuousLinearMap (Dm A' L) = sndForm (f.comp L) := by
  ext v
  simp [sndForm, Dm_apply]

theorem fstForm_pb (A' : E3 →L[ℝ] E3) (L : C2 →L[ℝ] C2) (f : E3 →L[ℝ] ℝ) :
    (fstForm f).compContinuousLinearMap (Dm A' L) = fstForm (f.comp A') := by
  ext v
  simp [fstForm, Dm_apply]

theorem w2_pb (D : W →L[ℝ] W) (α β : EndForm 1) :
    (w2 α β).compContinuousLinearMap D = w2 (α.compContinuousLinearMap D) (β.compContinuousLinearMap D) := by
  unfold w2
  rw [ContinuousAlternatingMap.wedge_compContinuousLinearMap]

theorem w3_pb (D : W →L[ℝ] W) (α β γ : EndForm 1) :
    (w3 α β γ).compContinuousLinearMap D =
      w3 (α.compContinuousLinearMap D) (β.compContinuousLinearMap D) (γ.compContinuousLinearMap D) := by
  unfold w3
  rw [← ContinuousAlternatingMap.wedge_compContinuousLinearMap, ← ContinuousAlternatingMap.wedge_compContinuousLinearMap]

theorem pb_add {k : ℕ} (D : W →L[ℝ] W) (α β : EndForm k) :
    (α + β).compContinuousLinearMap D = α.compContinuousLinearMap D + β.compContinuousLinearMap D := by
  ext v; simp

theorem pb_sub {k : ℕ} (D : W →L[ℝ] W) (α β : EndForm k) :
    (α - β).compContinuousLinearMap D = α.compContinuousLinearMap D - β.compContinuousLinearMap D := by
  ext v; simp

theorem pb_neg {k : ℕ} (D : W →L[ℝ] W) (α : EndForm k) :
    (-α).compContinuousLinearMap D = -α.compContinuousLinearMap D := by
  ext v; simp

theorem pb_smul {k : ℕ} (D : W →L[ℝ] W) (c : ℝ) (α : EndForm k) :
    (c • α).compContinuousLinearMap D = c • α.compContinuousLinearMap D := by
  ext v; simp

theorem pb_sum {k : ℕ} (D : W →L[ℝ] W) (s : Finset (Fin 3)) (f : Fin 3 → EndForm k) :
    (∑ i ∈ s, f i).compContinuousLinearMap D = ∑ i ∈ s, (f i).compContinuousLinearMap D := by
  ext v; simp [ContinuousAlternatingMap.sum_apply]

theorem sndForm_smul (c : ℝ) (f : C2 →L[ℝ] ℝ) : sndForm (c • f) = c • sndForm f := by
  ext v; simp [sndForm]

theorem sndForm_add (f g : C2 →L[ℝ] ℝ) : sndForm (f + g) = sndForm f + sndForm g := by
  ext v; simp [sndForm]

theorem sndForm_sub (f g : C2 →L[ℝ] ℝ) : sndForm (f - g) = sndForm f - sndForm g := by
  ext v; simp [sndForm]

theorem w2_smul_left (c : ℝ) (α β : EndForm 1) : w2 (c • α) β = c • w2 α β := by
  unfold w2; rw [ContinuousAlternatingMap.wedge_smul_left]

theorem w2_smul_right (c : ℝ) (α β : EndForm 1) : w2 α (c • β) = c • w2 α β := by
  unfold w2; rw [ContinuousAlternatingMap.wedge_smul_right]

theorem w2_add_left (α α' β : EndForm 1) : w2 (α + α') β = w2 α β + w2 α' β := by
  unfold w2; rw [ContinuousAlternatingMap.wedge_add_left]

theorem w2_add_right (α β β' : EndForm 1) : w2 α (β + β') = w2 α β + w2 α β' := by
  unfold w2; rw [ContinuousAlternatingMap.wedge_add_right]

theorem endV_L {L a b c} (h : LAdm L a b c) (z : C2) : endV (L z) = endV z := by
  simp [endV_eq, h.sq]

/-- `ξ_j^♭` pulled back. -/
theorem xiFlat_pb {L a b c} (h : LAdm L a b c) (A' : E3 →L[ℝ] E3) (j : Fin 3) (z : C2) (hz : 0 < sqNorm z) :
    (endXiFlat j (L z)).compContinuousLinearMap (Dm A' L) = ((a * b * c) * rh a b c j) • endXiFlat j z := by
  have hz' : 0 < sqNorm (L z) := by rw [h.sq]; exact hz
  unfold endXiFlat
  rw [sndForm_pb, ← sndForm_smul]
  congr 1
  refine ContinuousLinearMap.ext fun v => ?_
  have hdx : ∀ i, dx i (L z) (L v) = rh a b c i * dx i z v := fun i => by
    have := congrArg (fun F => F v) (h.dx i z); simpa using this
  have hth : thetaCLM (L z) (L v) = (a * b * c) * thetaCLM z v := by
    have := congrArg (fun F => F v) (h.th z); simpa using this
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply, smul_eq_mul, hdx, hth]
  simp only [Phi1RR2.dx_Xz, Phi1RR2.theta_Xz _ _ hz, Phi1RR2.theta_Xz _ _ hz', h.rotc, h.xhj, h.sq, endV_L h,
    Fin.sum_univ_three]
  have hsq := LAdm.sq_rh h.ha h.hb h.hc
  have hs0 := hsq 0
  have hs1 := hsq 1
  have hs2 := hsq 2
  rcases h.ha with rfl | rfl <;> rcases h.hb with rfl | rfl <;> rcases h.hc with rfl | rfl <;>
    simp [rh] <;> ring

theorem ext1 (α β : EndForm 1) (h : ∀ u, α ![u] = β ![u]) : α = β := by
  ext v
  have hv : v = ![v 0] := by funext i; fin_cases i; rfl
  rw [hv]; exact h _

theorem ext2 (α β : EndForm 2) (h : ∀ u v, α ![u, v] = β ![u, v]) : α = β := by
  ext v
  have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  rw [hv]; exact h _ _

theorem pb_apply1 (D : W →L[ℝ] W) (α : EndForm 1) (u : W) :
    α.compContinuousLinearMap D ![u] = α ![D u] := by
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1; funext i; fin_cases i; rfl

theorem pb_apply2 (D : W →L[ℝ] W) (α : EndForm 2) (u v : W) :
    α.compContinuousLinearMap D ![u, v] = α ![D u, D v] := by
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1; funext i; fin_cases i <;> rfl

theorem sndForm_apply (f : C2 →L[ℝ] ℝ) (u : W) : sndForm f ![u] = f u.2 := by
  simp [sndForm]

theorem endWTN_apply (j : Fin 3) (z : C2) (u v : W) :
    endWTN j z ![u, v] = theta z u.2 * dx j z v.2 - theta z v.2 * dx j z u.2 -
      endV z * (dx (j + 1) z u.2 * dx (j + 2) z v.2 - dx (j + 1) z v.2 * dx (j + 2) z u.2) := by
  unfold endWTN endTheta w2
  simp [sndForm_apply, ContinuousAlternatingMap.wedge_apply_one_one, thetaCLM_apply]

theorem endIW_apply (ia ib : Fin 3) (z : C2) (u : W) :
    endIW ia ib z ![u] = endWTN ib z ![endXi ia z, u] := by
  unfold endIW
  rw [ContinuousAlternatingMap.curryLeft_apply_apply]

/-- `W_j^TN` pulled back. -/
theorem WTN_pb {L a b c} (h : LAdm L a b c) (A' : E3 →L[ℝ] E3) (j : Fin 3) (z : C2) :
    (endWTN j (L z)).compContinuousLinearMap (Dm A' L) = ((a * b * c) * rh a b c j) • endWTN j z := by
  apply ext2; intro u v
  have hdx : ∀ i (w : W), dx i (L z) (L w.2) = rh a b c i * dx i z w.2 := fun i w => by
    have := congrArg (fun F => F w.2) (h.dx i z); simpa using this
  have hth : ∀ w : W, theta (L z) (L w.2) = (a * b * c) * theta z w.2 := fun w => by
    have := congrArg (fun F => F w.2) (h.th z); simpa [thetaCLM_apply] using this
  rw [pb_apply2, endWTN_apply]
  simp only [Dm_apply, endWTN_apply, hdx, hth, endV_L h, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  have := LAdm.prod_rh h.ha h.hb h.hc j
  linear_combination (-(endV z) * (dx (j + 1) z u.2 * dx (j + 2) z v.2 - dx (j + 1) z v.2 * dx (j + 2) z u.2)) * this

theorem IW_pb {L a b c} (h : LAdm L a b c) (A' : E3 →L[ℝ] E3) (ia ib : Fin 3) (z : C2) (hz : 0 < sqNorm z) :
    (endIW ia ib (L z)).compContinuousLinearMap (Dm A' L) = (rh a b c ia * rh a b c ib) • endIW ia ib z := by
  have hz' : 0 < sqNorm (L z) := by rw [h.sq]; exact hz
  apply ext1; intro u
  have hdx : ∀ i, dx i (L z) (L u.2) = rh a b c i * dx i z u.2 := fun i => by
    have := congrArg (fun F => F u.2) (h.dx i z); simpa using this
  have hth : theta (L z) (L u.2) = (a * b * c) * theta z u.2 := by
    have := congrArg (fun F => F u.2) (h.th z); simpa [thetaCLM_apply] using this
  rw [pb_apply1, endIW_apply, ContinuousAlternatingMap.smul_apply, endIW_apply, smul_eq_mul]
  simp only [Dm_apply, endXi, endWTN_apply, hdx, hth, Phi1RR2.dx_Xz, Phi1RR2.theta_Xz _ _ hz',
    Phi1RR2.theta_Xz _ _ hz, h.rotc, h.xhj, h.sq, endV_L h]
  fin_cases ib <;> rcases h.ha with rfl | rfl <;> rcases h.hb with rfl | rfl <;> rcases h.hc with rfl | rfl <;>
    simp [rh] <;> ring

theorem endBeta_pb {L a b c} (h : LAdm L a b c) (A' : E3 →L[ℝ] E3) (j : Fin 3) (z : C2) (hz : 0 < sqNorm z) :
    (endBeta j (L z)).compContinuousLinearMap (Dm A' L) = endBeta j z := by
  unfold endBeta
  simp only [pb_smul, pb_sub, pb_add, w2_pb, xiFlat_pb h A' _ z hz, IW_pb h A' _ _ z hz, w2_smul_left,
    w2_smul_right, smul_smul]
  fin_cases j <;> rcases h.ha with rfl | rfl <;> rcases h.hb with rfl | rfl <;> rcases h.hc with rfl | rfl <;>
    simp [rh, w2_add_right, w2_smul_right, smul_add, smul_smul]

theorem endBetaPsi_pb {L a b c} (h : LAdm L a b c) (A' : E3 →L[ℝ] E3) (z : C2) (hz : 0 < sqNorm z) :
    (endBetaPsi (L z)).compContinuousLinearMap (Dm A' L) = endBetaPsi z := by
  unfold endBetaPsi
  rw [pb_smul, pb_add, pb_smul, endBeta_pb h A' _ z hz, endBeta_pb h A' _ z hz]

theorem curry_pb {k : ℕ} (D : W →L[ℝ] W) (α : EndForm (k + 1)) (u : W) :
    (α.curryLeft (D u)).compContinuousLinearMap D = (α.compContinuousLinearMap D).curryLeft u := by
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.curryLeft_apply_apply]
  congr 1
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp

theorem endPhiTN_eq (P : Params) (n : E3) (z : C2) :
    endPhiTN P n z = w3 (lamEnd P 0 n) (lamEnd P 1 n) (lamEnd P 2 n) +
      ∑ i : Fin 3, ContinuousAlternatingMap.wedge (k := 1) (l := 2) (lamEnd P i n) ((P.gs ^ 2) • endWTN i z) := rfl

theorem wedge_smul_left' (c : ℝ) (α : EndForm 1) (β : EndForm 2) :
    ContinuousAlternatingMap.wedge (k := 1) (l := 2) (c • α) β = c • ContinuousAlternatingMap.wedge (k := 1) (l := 2) α β :=
  ContinuousAlternatingMap.wedge_smul_left _ _ _

theorem wedge_smul_right' (c : ℝ) (α : EndForm 1) (β : EndForm 2) :
    ContinuousAlternatingMap.wedge (k := 1) (l := 2) α (c • β) = c • ContinuousAlternatingMap.wedge (k := 1) (l := 2) α β :=
  ContinuousAlternatingMap.wedge_smul_right _ _ _

theorem w3_smul1 (c : ℝ) (α β γ : EndForm 1) : w3 (c • α) β γ = c • w3 α β γ := by
  unfold w3; rw [wedge_smul_left']

theorem w3_smul2 (c : ℝ) (α β γ : EndForm 1) : w3 α (c • β) γ = c • w3 α β γ := by
  unfold w3
  rw [show ContinuousAlternatingMap.wedge (k := 1) (l := 1) (c • β) γ = c • w2 β γ from w2_smul_left c β γ,
    wedge_smul_right']
  rfl

theorem w3_smul3 (c : ℝ) (α β γ : EndForm 1) : w3 α β (c • γ) = c • w3 α β γ := by
  unfold w3
  rw [show ContinuousAlternatingMap.wedge (k := 1) (l := 1) β (c • γ) = c • w2 β γ from w2_smul_right c β γ,
    wedge_smul_right']
  rfl

/-- Hypotheses on the base map `n ↦ A n` with linear part `A'`: the frame `λⁱ` transforms with signs `τ`, the vector `Z` is
equivariant. -/
structure NAdm (P : Params) (A : E3 → E3) (A' : E3 →L[ℝ] E3) (L : C2 →L[ℝ] C2) (τ : Fin 3 → ℝ) : Prop where
  lam : ∀ (n : E3) (i : Fin 3), (lamEnd P i (A n)).compContinuousLinearMap (Dm A' L) = τ i • lamEnd P i n
  Z : ∀ (n : E3) (z : C2), endZ P (A n) (L z) = Dm A' L (endZ P n z)

theorem endPhiTN_pb {L a b c} (h : LAdm L a b c) (P : Params) {A : E3 → E3} {A' : E3 →L[ℝ] E3} {τ : Fin 3 → ℝ}
    (hN : NAdm P A A' L τ) (h012 : τ 0 * τ 1 * τ 2 = 1) (hτ : ∀ i, τ i * ((a * b * c) * rh a b c i) = 1)
    (n : E3) (z : C2) :
    (endPhiTN P (A n) (L z)).compContinuousLinearMap (Dm A' L) = endPhiTN P n z := by
  have e0 := hN.lam n 0
  have e1 := hN.lam n 1
  have e2 := hN.lam n 2
  have hw : (w3 (lamEnd P 0 (A n)) (lamEnd P 1 (A n)) (lamEnd P 2 (A n))).compContinuousLinearMap (Dm A' L) =
      w3 (lamEnd P 0 n) (lamEnd P 1 n) (lamEnd P 2 n) := by
    rw [w3_pb, e0, e1, e2, w3_smul1, w3_smul2, w3_smul3, smul_smul, smul_smul, h012, one_smul]
  have hs : ∀ i : Fin 3, (ContinuousAlternatingMap.wedge (k := 1) (l := 2) (lamEnd P i (A n))
      ((P.gs ^ 2) • endWTN i (L z))).compContinuousLinearMap (Dm A' L) =
      ContinuousAlternatingMap.wedge (k := 1) (l := 2) (lamEnd P i n) ((P.gs ^ 2) • endWTN i z) := by
    intro i
    rw [← ContinuousAlternatingMap.wedge_compContinuousLinearMap, hN.lam n i, pb_smul, WTN_pb h A' i z]
    simp only [wedge_smul_left', wedge_smul_right', smul_smul]
    rw [show (P.gs ^ 2 * ((a * b * c) * rh a b c i) * τ i) = P.gs ^ 2 from by linear_combination (P.gs ^ 2) * hτ i]
  rw [endPhiTN_eq, endPhiTN_eq, pb_add, pb_sum, hw, Finset.sum_congr rfl (fun i _ => hs i)]

theorem endGammaA_pb {L a b c} (h : LAdm L a b c) (P : Params) {A : E3 → E3} {A' : E3 →L[ℝ] E3} {τ : Fin 3 → ℝ}
    (hN : NAdm P A A' L τ) (h012 : τ 0 * τ 1 * τ 2 = 1) (hτ : ∀ i, τ i * ((a * b * c) * rh a b c i) = 1)
    (n : E3) (z : C2) :
    (endGammaA P (A n) (L z)).compContinuousLinearMap (Dm A' L) = endGammaA P n z := by
  unfold endGammaA
  rw [pb_smul, hN.Z, curry_pb, endPhiTN_pb h P hN h012 hτ]

theorem pb_comp_gen {E₁ E₂ E₃' : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃'] [NormedSpace ℝ E₃'] {k : ℕ} (α : E₁ [⋀^Fin k]→L[ℝ] ℝ) (f : E₂ →L[ℝ] E₁) (g : E₃' →L[ℝ] E₂) :
    (α.compContinuousLinearMap f).compContinuousLinearMap g = α.compContinuousLinearMap (f.comp g) := by
  ext v
  simp [ContinuousAlternatingMap.compContinuousLinearMap_apply]

/-- Invariance of a basic form under a map `T` of `W` covering a map `S` of `NX`. -/
theorem basicPull_invOn (P : Params) {k : ℕ} (ψ : NX → NX [⋀^Fin k]→L[ℝ] ℝ) (T : W → W) (S : NX → NX)
    (hT : Differentiable ℝ T) (hS : Differentiable ℝ S) (hcomm : ∀ w, endXmap P (T w) = S (endXmap P w))
    (R : Set W) (U : Set NX) (hR : ∀ w ∈ R, endXmap P w ∈ U) (h : NXInv ψ S U) :
    EndInvOn (basicPull P ψ) T R := by
  intro w hw
  have hE : Differentiable ℝ (endXmap P) := (contDiff_endXmap_X1 P).differentiable (by simp)
  have h1 : fderiv ℝ (endXmap P ∘ T) w = (fderiv ℝ (endXmap P) (T w)).comp (fderiv ℝ T w) :=
    fderiv_comp w (hE (T w)) (hT w)
  have e : endXmap P ∘ T = S ∘ endXmap P := funext hcomm
  have h2 : fderiv ℝ (S ∘ endXmap P) w = (fderiv ℝ S (endXmap P w)).comp (fderiv ℝ (endXmap P) w) :=
    fderiv_comp w (hS _) (hE w)
  rw [e, h2] at h1
  unfold basicPull
  rw [pb_comp_gen, ← h1, hcomm w, ← pb_comp_gen, h _ (hR w hw)]

theorem endCut_L {L a b c} (h : LAdm L a b c) (P : Params) (z : C2) : endCut P (L z) = endCut P z := by
  unfold endCut; rw [h.sq]

theorem endCut_ne_zero (P : Params) (z : C2) (h : endCut P z ≠ 0) : 0 < sqNorm z := by
  by_contra hh
  have h0 : sqNorm z = 0 := le_antisymm (not_lt.1 hh) (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
  apply h
  unfold endCut
  rw [h0]
  apply Real.smoothTransition.zero_of_nonpos
  simp

/-- Invariance of `Γ_W` from the invariance of its three pieces. -/
theorem endGammaW_invOn {L a b c} (h : LAdm L a b c) (P : Params) (φe : NX → NX [⋀^Fin 3]→L[ℝ] ℝ) (T : W → W)
    (A : E3 → E3) (A' : E3 →L[ℝ] E3) (τ : Fin 3 → ℝ) (hN : NAdm P A A' L τ) (h012 : τ 0 * τ 1 * τ 2 = 1)
    (hτ : ∀ i, τ i * ((a * b * c) * rh a b c i) = 1) (hT : ∀ w, T w = (A w.1, L w.2))
    (hD : ∀ w, fderiv ℝ T w = Dm A' L) (R : Set W) (hK : EndInvOn (basicPull P (endRadialK φe)) T R) :
    EndInvOn (endGammaW P φe) T R := by
  intro w hw
  have hcut : endCut P (T w).2 = endCut P w.2 := by rw [hT]; exact endCut_L h P _
  unfold endGammaW
  show ((endCut P (T w).2 • endGammaCore P φe (T w))).compContinuousLinearMap (fderiv ℝ T w) = _
  rw [hcut, hD, pb_smul]
  by_cases h0 : endCut P w.2 = 0
  · rw [h0, zero_smul, zero_smul]
  · refine congrArg (fun x => endCut P w.2 • x) ?_
    have hz := endCut_ne_zero P _ h0
    have hK' := hK w hw
    rw [hD] at hK'
    unfold endGammaCore
    rw [pb_add, pb_add, pb_smul, hT]
    simp only
    rw [endGammaA_pb h P hN h012 hτ, endBetaPsi_pb h A' _ hz, ← hT, hK']

/-! ### The deck maps `z ↦ iz`, `z ↦ Jz` -/

theorem tauL_i (z : C2) : tauL (1, false) z = ShellWT.iMul z := by
  rw [tauL_apply]; simp [ShellWT.iMul, Prod.ext_iff]

theorem tauL_J (z : C2) : tauL (0, true) z = Jq z := by
  rw [tauL_apply]; simp

theorem xh_iMul (z : C2) : xh (ShellWT.iMul z) = ![1 * xh z 0, 1 * xh z 1, 1 * xh z 2] := by
  ext i; fin_cases i <;> simp [xh, ShellWT.iMul, Complex.mul_re, Complex.mul_im, Complex.normSq_apply] <;> ring

theorem xh_Jq (z : C2) : xh (Jq z) = ![(-1) * xh z 0, (-1) * xh z 1, (-1) * xh z 2] := by
  ext i; fin_cases i <;> simp [xh, Jq, EndModel.J, Complex.mul_re, Complex.mul_im, Complex.normSq_apply] <;> ring

theorem lAdm_i : LAdm (tauL (1, false)) 1 1 1 where
  sq := sqNorm_tauL _
  xhE := fun z => by rw [tauL_i, xh_iMul]
  th := fun z => by
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [ContinuousLinearMap.comp_apply, tauL_i, ContinuousLinearMap.smul_apply, smul_eq_mul, thetaCLM_apply,
      ShellWT.theta_iMul]
    ring
  ha := Or.inl rfl
  hb := Or.inl rfl
  hc := Or.inl rfl

theorem lAdm_J : LAdm (tauL (0, true)) (-1) (-1) (-1) where
  sq := sqNorm_tauL _
  xhE := fun z => by rw [tauL_J, xh_Jq]
  th := fun z => by
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [ContinuousLinearMap.comp_apply, tauL_J, ContinuousLinearMap.smul_apply, smul_eq_mul, thetaCLM_apply,
      ShellWT.theta_J]
    ring
  ha := Or.inr rfl
  hb := Or.inr rfl
  hc := Or.inr rfl

theorem endX_eps {L ε} (h : LAdm L ε ε ε) (P : Params) (z : C2) : endX P (L z) = ε • endX P z := by
  ext i
  fin_cases i <;> simp [endX, Xt, h.xhE z] <;> ring

theorem nAdm_q8 {L ε} (h : LAdm L ε ε ε) (P : Params) : NAdm P id (ContinuousLinearMap.id ℝ E3) L (fun _ => 1) where
  lam := fun n i => by
    apply ext1; intro u
    rw [pb_apply1, one_smul]
    fin_cases i <;> simp [lamEnd, dnW, fstForm, Dm_apply]
  Z := fun n z => by
    have hx := endX_eps h P z
    have h2 : ε * ε = 1 := by rcases h.ha with rfl | rfl <;> norm_num
    unfold endZ
    rw [hx, Dm_apply]
    refine Prod.ext ?_ (by simp)
    simp only [id]
    ext i
    fin_cases i <;> simp [PiLp.smul_apply] <;> (rcases h.ha with rfl | rfl <;> ring)

theorem endXmap_mem (P : Params) (hr1 : P.r1 = P.LT / 4) (w : W) (hw : w ∈ x3R P) :
    endXmap P w ∈ {p : NX | ‖p.2‖ < 3 * P.LT / 8} := by
  show ‖P.gs • Xt w.2‖ < 3 * P.LT / 8
  rw [norm_smul, npd_norm_Xt, Real.norm_of_nonneg P.gs_pos.le]
  have : P.gs * sqNorm w.2 < 3 * P.r1 / 2 := hw
  rw [hr1] at this
  linarith

theorem q8_skeleton {L : C2 →L[ℝ] C2} {ε : ℝ} (h : LAdm L ε ε ε) (P : Params) (hr1 : P.r1 = P.LT / 4)
    (φe : NX → NX [⋀^Fin 3]→L[ℝ] ℝ) (hc : ContinuousOn φe {p : NX | ‖p.2‖ < 3 * P.LT / 8})
    (hσ : NXInv φe (fun p : NX => (p.1, ε • p.2)) {p : NX | ‖p.2‖ < 3 * P.LT / 8})
    (T : W → W) (hT : ∀ w, T w = (w.1, L w.2)) : EndInvOn (endGammaW P φe) T (x3R P) := by
  have hε := h.ha
  have hε1 : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
  have hTf : T = ⇑(Dm (ContinuousLinearMap.id ℝ E3) L) := funext fun w => by rw [hT]; rfl
  have hD : ∀ w, fderiv ℝ T w = Dm (ContinuousLinearMap.id ℝ E3) L := fun w => by
    rw [hTf]; exact ContinuousLinearMap.fderiv _
  refine endGammaW_invOn h P φe T id (ContinuousLinearMap.id ℝ E3) (fun _ => 1) (nAdm_q8 h P) (by norm_num)
    (fun i => ?_) hT hD _ ?_
  · rcases hε with rfl | rfl <;> fin_cases i <;> simp [rh]
  · have hSd : ∀ p : NX, (fun p : NX => (p.1, ε • p.2)) p = (id p.1, (ε • ContinuousLinearMap.id ℝ E3) p.2) :=
      fun p => by simp
    refine basicPull_invOn P (endRadialK φe) T (fun p : NX => (p.1, ε • p.2)) ?_ ?_ ?_ _ _ (endXmap_mem P hr1) ?_
    · rw [hTf]; exact (Dm (ContinuousLinearMap.id ℝ E3) L).differentiable
    · fun_prop
    · intro w
      rw [hT]
      simp [endXmap, endX_eps h]
    · exact endRadialK_inv'_X1 φe _ id (ε • ContinuousLinearMap.id ℝ E3) hSd
        (fun X => by simp [norm_smul, hε1]) differentiable_id _ hc hσ

theorem endGammaW_Q8'_X3 (P : Params) (hr1 : P.r1 = P.LT / 4) (φe : NX → NX [⋀^Fin 3]→L[ℝ] ℝ)
    (hc : ContinuousOn φe {p : NX | ‖p.2‖ < 3 * P.LT / 8})
    (hσ : NXInv φe nxSigma {p : NX | ‖p.2‖ < 3 * P.LT / 8}) : Q8InvOn (endGammaW P φe) P := by
  constructor
  · have h1 : NXInv φe (fun p : NX => (p.1, (1 : ℝ) • p.2)) {p : NX | ‖p.2‖ < 3 * P.LT / 8} := by
      have : (fun p : NX => (p.1, (1 : ℝ) • p.2)) = id := by funext p; simp
      rw [this]; intro p _; ext v; simp
    exact q8_skeleton lAdm_i P hr1 φe hc h1 _ (fun w => by simp [tauL_apply])
  · have h1 : NXInv φe (fun p : NX => (p.1, (-1 : ℝ) • p.2)) {p : NX | ‖p.2‖ < 3 * P.LT / 8} := by
      have : (fun p : NX => (p.1, (-1 : ℝ) • p.2)) = nxSigma := by funext p; simp [nxSigma]
      rw [this]; exact hσ
    exact q8_skeleton lAdm_J P hr1 φe hc h1 _ (fun w => by simp [tauL_apply])

/-! ### The lifts of `coreGroup` -/

/-- `⟨z, v⟩ = z̄₁v₁ + z̄₂v₂`. -/
def ipC (z v : C2) : ℂ := conj z.1 * v.1 + conj z.2 * v.2

theorem sqNorm_add_ip (z v : C2) : sqNorm (z + v) = sqNorm z + sqNorm v + 2 * (ipC z v).re := by
  simp [sqNorm, ipC, Complex.normSq_apply, Complex.mul_re]
  ring

theorem ip_re_pres (L : C2 →L[ℝ] C2) (hsq : ∀ z, sqNorm (L z) = sqNorm z) (z v : C2) :
    (ipC (L z) (L v)).re = (ipC z v).re := by
  have h1 := sqNorm_add_ip (L z) (L v)
  have h2 := sqNorm_add_ip z v
  rw [← map_add, hsq, hsq z, hsq v] at h1
  linarith

theorem ip_im_eq (z v : C2) : (ipC z v).im = (ipC (Complex.I • z) v).re := by
  simp [ipC, Complex.mul_re, Complex.mul_im]
  ring

theorem theta_unitary (L : C2 →L[ℝ] C2) (hsq : ∀ z, sqNorm (L z) = sqNorm z)
    (hi : ∀ z, L (Complex.I • z) = Complex.I • L z) (z : C2) : (thetaCLM (L z)).comp L = thetaCLM z := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [ContinuousLinearMap.comp_apply, thetaCLM_apply]
  have h : (ipC (L z) (L v)).im = (ipC z v).im := by
    rw [ip_im_eq, ← hi, ip_re_pres L hsq, ← ip_im_eq]
  unfold theta
  rw [hsq z]
  have e1 : conj (L z).1 * (L v).1 + conj (L z).2 * (L v).2 = ipC (L z) (L v) := rfl
  have e2 : conj z.1 * v.1 + conj z.2 * v.2 = ipC z v := rfl
  rw [e1, e2, h]

theorem rho_val (g : coreGroup) : ((rho g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
    rhoMat g.1 := rfl

theorem core_signs (g : coreGroup) :
    (s4 g.1 = 1 ∨ s4 g.1 = -1) ∧ (s5 g.1 = 1 ∨ s5 g.1 = -1) ∧ s6 g.1 = s4 g.1 * s5 g.1 := by
  refine ⟨?_, ?_, cc_s6_eq g.2⟩
  · rcases Pi_signs g.2.1 with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> simp [a]
  · rcases Pi_signs g.2.1 with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> simp [b]

theorem lAdm_core (g : coreGroup) (L : C2 →L[ℝ] C2) (hsq : ∀ z, sqNorm (L z) = sqNorm z)
    (hi : ∀ z, L (Complex.I • z) = Complex.I • L z)
    (hxh : ∀ z, xh (L z) = Matrix.mulVec ((rho g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ) (xh z)) : LAdm L (s6 g.1) (s4 g.1) (s5 g.1) where
  sq := hsq
  xhE := fun z => by
    rw [hxh z, rho_val]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, rhoMat]
  th := fun z => by
    obtain ⟨h4, h5, h6⟩ := core_signs g
    have : s6 g.1 * s4 g.1 * s5 g.1 = 1 := by
      rw [h6]; rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5 <;> rw [h4, h5] <;> norm_num
    rw [this, one_smul]
    exact theta_unitary L hsq hi z
  ha := by
    obtain ⟨h4, h5, h6⟩ := core_signs g
    rw [h6]; rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5 <;> rw [h4, h5] <;> norm_num
  hb := (core_signs g).1
  hc := (core_signs g).2.1

theorem nAdm_core (P : Params) (g : coreGroup) (L : C2 →L[ℝ] C2) (h : LAdm L (s6 g.1) (s4 g.1) (s5 g.1)) :
    ∃ A' : E3 →L[ℝ] E3, (∀ n, HasFDerivAt (coreN g.1) A' n) ∧
      NAdm P (coreN g.1) A' L (fun i => rhoMat g.1 i i) := by
  obtain ⟨d2, hd1, hd⟩ := cc_coreN_hasFDeriv g.2
  obtain ⟨h4, h5, h6⟩ := core_signs g
  refine ⟨LinearMap.toContinuousLinearMap (ccA (s4 g.1) (s5 g.1) (s6 g.1) d2), hd, ?_, ?_⟩
  · intro n i
    apply ext1; intro u
    rw [pb_apply1, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5 <;>
      fin_cases i <;> simp [lamEnd, dnW, fstForm, Dm_apply, ccA, hd1, rhoMat, h4, h5, h6] <;> (try ring_nf) <;> try simp
  · intro n z
    have hxh := h.xhE z
    unfold endZ
    rw [Dm_apply]
    refine Prod.ext ?_ (by simp)
    ext i
    rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5 <;>
      fin_cases i <;> simp [endX, Xt, hxh, ccA, hd1, h4, h5, h6] <;> ring

def mCore_def (a b c : ℝ) : E3 →ₗ[ℝ] E3 where
  toFun X := WithLp.toLp 2 ![a * X 0, b * X 1, c * X 2]
  map_add' X Y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r X := by ext i; fin_cases i <;> simp <;> ring

theorem endGammaW_core'_X3 (P : Params) (hr1 : P.r1 = P.LT / 4) (φe : NX → NX [⋀^Fin 3]→L[ℝ] ℝ)
    (hc : ContinuousOn φe {p : NX | ‖p.2‖ < 3 * P.LT / 8})
    (hcore : ∀ g : coreGroup, NXInv φe (coreActNX g) {p : NX | ‖p.2‖ < 3 * P.LT / 8}) :
    CoreLiftInvOn (endGammaW P φe) P := by
  intro g L hsq hi hJ hxh
  have hL := lAdm_core g L hsq hi hxh
  obtain ⟨A', hA'd, hN⟩ := nAdm_core P g L hL
  obtain ⟨h4, h5, h6⟩ := core_signs g
  have hTf : (fun w : W => (coreN g.1 w.1, L w.2)) = fun w => (coreN g.1 w.1, L w.2) := rfl
  have hD : ∀ w : W, fderiv ℝ (fun w : W => (coreN g.1 w.1, L w.2)) w = Dm A' L := fun w => by
    have h1 : HasFDerivAt (fun w : W => coreN g.1 w.1) (A'.comp (ContinuousLinearMap.fst ℝ E3 C2)) w :=
      (hA'd w.1).comp w (ContinuousLinearMap.fst ℝ E3 C2).hasFDerivAt
    have h2 : HasFDerivAt (fun w : W => L w.2) (L.comp (ContinuousLinearMap.snd ℝ E3 C2)) w :=
      L.hasFDerivAt.comp w (ContinuousLinearMap.snd ℝ E3 C2).hasFDerivAt
    exact (h1.prodMk h2).fderiv
  have hdiffT : Differentiable ℝ (fun w : W => (coreN g.1 w.1, L w.2)) := fun w =>
    ((hA'd w.1).comp w (ContinuousLinearMap.fst ℝ E3 C2).hasFDerivAt).differentiableAt.prodMk
      (L.differentiableAt.comp w (ContinuousLinearMap.snd ℝ E3 C2).differentiableAt)
  refine endGammaW_invOn hL P φe _ (coreN g.1) A' (fun i => rhoMat g.1 i i) hN ?_ ?_ (fun w => rfl) hD _ ?_
  · simp only [rhoMat]
    rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5 <;> simp [h4, h5, h6]
  · intro i
    simp only [rhoMat, rh]
    rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5 <;> fin_cases i <;> simp [h4, h5, h6]
  · set M : E3 →L[ℝ] E3 := LinearMap.toContinuousLinearMap (mCore_def (s4 g.1) (s5 g.1) (s6 g.1)) with hM
    have hMa : ∀ X, M X = WithLp.toLp 2 ![s4 g.1 * X 0, s5 g.1 * X 1, s6 g.1 * X 2] := fun X => rfl
    have hSd : ∀ p : NX, coreActNX g p = (coreN g.1 p.1, M p.2) := fun p => by
      refine Prod.ext rfl ?_
      rw [hMa]
      ext i
      fin_cases i <;> simp [coreActNX, xtOf, xOfXt, Matrix.mulVec, dotProduct, Fin.sum_univ_three, rho_val, rhoMat] <;> ring
    have hMn : ∀ X, ‖M X‖ = ‖X‖ := fun X => by
      rw [hMa]
      simp only [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      congr 1
      simp
      rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5 <;> simp [h4, h5, h6]
    have hfd : Differentiable ℝ (coreN g.1) := fun n => (hA'd n).differentiableAt
    refine basicPull_invOn P (endRadialK φe) _ (coreActNX g) hdiffT ?_ ?_ _ _ (endXmap_mem P hr1) ?_
    · have : coreActNX g = fun p : NX => (coreN g.1 p.1, M p.2) := funext hSd
      rw [this]
      exact (hfd.comp differentiable_fst).prodMk (M.differentiable.comp differentiable_snd)
    · intro w
      show endXmap P (coreN g.1 w.1, L w.2) = coreActNX g (endXmap P w)
      rw [hSd]
      refine Prod.ext rfl ?_
      show endX P (L w.2) = M (endX P w.2)
      rw [hMa]
      ext i
      have hxh' := hL.xhE w.2
      fin_cases i <;> simp [endX, Xt, hxh'] <;> ring
    · exact endRadialK_inv'_X1 φe (coreActNX g) (coreN g.1) M hSd hMn hfd _ hc (hcore g)

end X3b
end Approx
end EinsteinSmallDiameter
