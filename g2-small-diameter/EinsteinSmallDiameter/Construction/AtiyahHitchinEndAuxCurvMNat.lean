import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxCurvG
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxCurvMClosed

/-!
# Naturality of the coordinate curvature under linear isometries (helper file for `coordRm_model`)

`NatHyp.coordRm_nat`: if `A` (matrix `M`, orthogonal) preserves the coefficient field `P` then
`coordRm P (A z) (M x) (M y) (M w) = M (coordRm P z x y w)`. Proof by the basis-free objects `bil`, `Dd`, `GamV`, `RmV`.
-/

open scoped ContDiff ComplexConjugate Matrix
namespace EinsteinSmallDiameter.Construction.AHEndAux
open EinsteinSmallDiameter.Construction AHEndModel

/-- the vector with real coordinates `v` -/
noncomputable def evC (v : Fin 4 → ℝ) : C2 := ∑ i, v i • basis i

/-- the bilinear form `∑ P_ab x_a y_b` -/
noncomputable def bil (P : C2 → Fin 4 → Fin 4 → ℝ) (z : C2) (x y : Fin 4 → ℝ) : ℝ :=
  ∑ a, ∑ b, P z a b * x a * y b

theorem fderiv_evC (f : C2 → ℝ) (z : C2) (v : Fin 4 → ℝ) :
    fderiv ℝ f z (evC v) = ∑ i, v i * fderiv ℝ f z (basis i) := by
  simp [evC, map_sum, map_smul]

theorem bil_hasFDerivAt (P : C2 → Fin 4 → Fin 4 → ℝ) (z : C2)
    (hd : ∀ a b, DifferentiableAt ℝ (fun w => P w a b) z) (x y : Fin 4 → ℝ) :
    HasFDerivAt (fun w => bil P w x y)
      (∑ a, ∑ b, (x a * y b) • fderiv ℝ (fun w => P w a b) z) z := by
  unfold bil
  refine HasFDerivAt.fun_sum fun a _ => ?_
  refine HasFDerivAt.fun_sum fun b _ => ?_
  have := ((hd a b).hasFDerivAt).mul_const (x a) |>.mul_const (y b)
  refine this.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [smul_apply, smul_eq_mul]
  ring

/-- `D_v b(x,y)`. -/
noncomputable def Dd (P : C2 → Fin 4 → Fin 4 → ℝ) (z : C2) (v x y : Fin 4 → ℝ) : ℝ :=
  fderiv ℝ (fun w => bil P w x y) z (evC v)

theorem Dd_eq (P : C2 → Fin 4 → Fin 4 → ℝ) (z : C2)
    (hd : ∀ a b, DifferentiableAt ℝ (fun w => P w a b) z) (v x y : Fin 4 → ℝ) :
    Dd P z v x y = ∑ a, ∑ b, ∑ i, v i * x a * y b * dP P z i a b := by
  unfold Dd
  rw [(bil_hasFDerivAt P z hd x y).fderiv]
  simp only [sum_apply, smul_apply, smul_eq_mul, fderiv_evC]
  simp only [dP, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  ring


theorem diff_dP (P : C2 → Fin 4 → Fin 4 → ℝ) (z : C2) (hP : ∀ a b, ContDiffAt ℝ ∞ (fun w => P w a b) z)
    (j a b : Fin 4) : DifferentiableAt ℝ (fun w => dP P w j a b) z := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ (fun w => P w a b)) z := (hP a b).fderiv_right (by norm_num)
  exact (h1.clm_apply contDiffAt_const).differentiableAt (by norm_num)

theorem diff_coordGamma (P : C2 → Fin 4 → Fin 4 → ℝ) (z : C2) (hP : ∀ a b, ContDiffAt ℝ ∞ (fun w => P w a b) z)
    (hu : IsUnit (Matrix.of (P z)).det) (l j k : Fin 4) :
    DifferentiableAt ℝ (fun w => coordGamma P w l j k) z := by
  have hPd : ∀ a b, DifferentiableAt ℝ (fun w => P w a b) z := fun a b =>
    (hP a b).differentiableAt (by norm_num)
  have e : (fun w => coordGamma P w l j k) = fun w => (1 / 2 : ℝ) * ∑ m, (Matrix.of (P w))⁻¹ l m *
      (dP P w j k m + dP P w k j m - dP P w m j k) := rfl
  rw [e]
  refine (DifferentiableAt.fun_sum fun m _ => ?_).const_mul _
  exact (differentiableAt_inv_entry P z hPd hu l m).mul
    (((diff_dP P z hP j k m).add (diff_dP P z hP k j m)).sub (diff_dP P z hP m j k))

/-- Christoffel contraction `Γ(x,y)^k = ∑ Γ^k_{ij} x_i y_j`. -/
noncomputable def GamV (P : C2 → Fin 4 → Fin 4 → ℝ) (z : C2) (x y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun k => ∑ i, ∑ j, coordGamma P z k i j * x i * y j

/-- `∑_a P_{ba} Γ^a_{ij} = ½ D_{ijb}`. -/
theorem P_mul_coordGamma (P : C2 → Fin 4 → Fin 4 → ℝ) (z : C2) (hu : IsUnit (Matrix.of (P z)).det)
    (b i j : Fin 4) :
    ∑ a, P z b a * coordGamma P z a i j = (1 / 2) * (dP P z i j b + dP P z j i b - dP P z b i j) := by
  have h := Matrix.mul_nonsing_inv _ hu
  have h2 : ∀ l, ∑ a, P z b a * (Matrix.of (P z))⁻¹ a l = if b = l then 1 else 0 := by
    intro l
    have := congrFun (congrFun h b) l
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  unfold coordGamma
  have : ∀ a, P z b a * ((1 / 2) * ∑ l : Fin 4, (Matrix.of (P z))⁻¹ a l * (dP P z i j l + dP P z j i l - dP P z l i j))
      = (1 / 2) * ∑ l : Fin 4, (P z b a * (Matrix.of (P z))⁻¹ a l) * (dP P z i j l + dP P z j i l - dP P z l i j) := by
    intro a; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [Finset.sum_congr rfl (fun a _ => this a), ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  have h3 : ∀ l : Fin 4, ∑ a, (P z b a * (Matrix.of (P z))⁻¹ a l) * (dP P z i j l + dP P z j i l - dP P z l i j)
      = (if b = l then 1 else 0) * (dP P z i j l + dP P z j i l - dP P z l i j) := by
    intro l; rw [← Finset.sum_mul, h2]
  simp_rw [h3]
  simp


theorem bil_GamV (P : C2 → Fin 4 → Fin 4 → ℝ) (z : C2) (hP : ∀ a b, ContDiffAt ℝ ∞ (fun w => P w a b) z)
    (hu : IsUnit (Matrix.of (P z)).det) (hsym : ∀ a b, P z a b = P z b a) (x y c : Fin 4 → ℝ) :
    bil P z (GamV P z x y) c = (1 / 2) * (Dd P z x y c + Dd P z y x c - Dd P z c x y) := by
  have hPd : ∀ a b, DifferentiableAt ℝ (fun w => P w a b) z := fun a b =>
    (hP a b).differentiableAt (by norm_num)
  have h1 : ∀ b, ∑ a, P z a b * GamV P z x y a = ∑ i, ∑ j, x i * y j *
      ((1 / 2) * (dP P z i j b + dP P z j i b - dP P z b i j)) := by
    intro b
    simp only [GamV, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← P_mul_coordGamma P z hu b i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hsym a b]; ring
  have h2 : bil P z (GamV P z x y) c = ∑ b, c b * ∑ a, P z a b * GamV P z x y a := by
    unfold bil
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [h2]
  simp only [h1, Dd_eq P z hPd, Fin.sum_univ_four]
  ring


theorem eq_of_bil_eq (P : C2 → Fin 4 → Fin 4 → ℝ) (z : C2) (hu : IsUnit (Matrix.of (P z)).det)
    (hsym : ∀ a b, P z a b = P z b a) {u u' : Fin 4 → ℝ} (h : ∀ c, bil P z u c = bil P z u' c) : u = u' := by
  have key : (Matrix.of (P z)).mulVec (u - u') = 0 := by
    funext b
    have := h (Pi.single b 1)
    simp only [bil, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at this
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib,
      Pi.zero_apply]
    have e : ∀ v : Fin 4 → ℝ, ∑ a, P z b a * v a = ∑ a, P z a b * v a := fun v =>
      Finset.sum_congr rfl fun a _ => by rw [hsym a b]
    rw [e, e]
    linarith
  exact sub_eq_zero.1 (Matrix.eq_zero_of_mulVec_eq_zero hu.ne_zero key)

/-- Derivative of the Christoffel contraction. -/
noncomputable def dGamV (P : C2 → Fin 4 → Fin 4 → ℝ) (z : C2) (v x y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun l => fderiv ℝ (fun w => GamV P w x y l) z (evC v)

/-- `R(x,y)w` as `D_xΓ(y,w) - D_yΓ(x,w) + Γ(x,Γ(y,w)) - Γ(y,Γ(x,w))`. -/
noncomputable def RmV (P : C2 → Fin 4 → Fin 4 → ℝ) (z : C2) (x y w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun l => dGamV P z x y w l - dGamV P z y x w l +
    (GamV P z x (GamV P z y w) l - GamV P z y (GamV P z x w) l)

/-- Hypotheses for the naturality of the coordinate curvature under a linear map `A` with matrix `M`. -/
structure NatHyp (P : C2 → Fin 4 → Fin 4 → ℝ) (U : Set C2) (A : C2 →L[ℝ] C2)
    (M : Matrix (Fin 4) (Fin 4) ℝ) : Prop where
  isOpen : IsOpen U
  mapsTo : ∀ w ∈ U, A w ∈ U
  smooth : ∀ w ∈ U, ∀ a b, ContDiffAt ℝ ∞ (fun w => P w a b) w
  unit : ∀ w ∈ U, IsUnit (Matrix.of (P w)).det
  symm : ∀ w a b, P w a b = P w b a
  orth : Mᵀ * M = 1
  hA : ∀ b, A (basis b) = evC (fun a => M a b)
  inv : ∀ w ∈ U, ∀ x y, bil P (A w) (M.mulVec x) (M.mulVec y) = bil P w x y

namespace NatHyp
variable {P : C2 → Fin 4 → Fin 4 → ℝ} {U : Set C2} {A : C2 →L[ℝ] C2} {M : Matrix (Fin 4) (Fin 4) ℝ}
  (h : NatHyp P U A M)
include h

theorem orth' : M * Mᵀ = 1 := mul_eq_one_comm.1 h.orth

theorem mulVec_mulVec_T (c : Fin 4 → ℝ) : M.mulVec (Mᵀ.mulVec c) = c := by
  rw [Matrix.mulVec_mulVec, h.orth', Matrix.one_mulVec]

theorem A_evC (v : Fin 4 → ℝ) : A (evC v) = evC (M.mulVec v) := by
  simp only [evC, map_sum, map_smul, h.hA, Matrix.mulVec, dotProduct, Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_comm]

theorem diff_entries {w : C2} (hw : w ∈ U) (a b : Fin 4) : DifferentiableAt ℝ (fun w => P w a b) w :=
  (h.smooth w hw a b).differentiableAt (by norm_num)

theorem chain (f : C2 → ℝ) (z : C2) (hf : DifferentiableAt ℝ f (A z)) (v : C2) :
    fderiv ℝ (fun w => f (A w)) z v = fderiv ℝ f (A z) (A v) := by
  have := hf.hasFDerivAt.comp z A.hasFDerivAt
  have e : fderiv ℝ (fun w => f (A w)) z = (fderiv ℝ f (A z)).comp A := this.fderiv
  rw [e]; rfl

theorem Dd_inv {z : C2} (hz : z ∈ U) (v x y : Fin 4 → ℝ) :
    Dd P (A z) (M.mulVec v) (M.mulVec x) (M.mulVec y) = Dd P z v x y := by
  unfold Dd
  have hd : DifferentiableAt ℝ (fun w => bil P w (M.mulVec x) (M.mulVec y)) (A z) :=
    (bil_hasFDerivAt P (A z) (h.diff_entries (h.mapsTo z hz)) _ _).differentiableAt
  rw [← h.A_evC, ← h.chain _ z hd]
  have hev : (fun w => bil P (A w) (M.mulVec x) (M.mulVec y)) =ᶠ[nhds z] fun w => bil P w x y := by
    filter_upwards [h.isOpen.mem_nhds hz] with w hw using h.inv w hw x y
  rw [hev.fderiv_eq]

end NatHyp


namespace NatHyp
variable {P : C2 → Fin 4 → Fin 4 → ℝ} {U : Set C2} {A : C2 →L[ℝ] C2} {M : Matrix (Fin 4) (Fin 4) ℝ}
  (h : NatHyp P U A M)
include h

theorem GamV_nat {z : C2} (hz : z ∈ U) (x y : Fin 4 → ℝ) :
    GamV P (A z) (M.mulVec x) (M.mulVec y) = M.mulVec (GamV P z x y) := by
  have hz' := h.mapsTo z hz
  refine eq_of_bil_eq P (A z) (h.unit _ hz') (h.symm _) fun c => ?_
  obtain ⟨c', rfl⟩ : ∃ c', c = M.mulVec c' := ⟨_, (h.mulVec_mulVec_T c).symm⟩
  rw [bil_GamV P (A z) (h.smooth _ hz') (h.unit _ hz') (h.symm _), h.inv z hz,
    bil_GamV P z (h.smooth z hz) (h.unit z hz) (h.symm z)]
  simp only [h.Dd_inv hz]

theorem diff_GamV {z : C2} (hz : z ∈ U) (x y : Fin 4 → ℝ) (l : Fin 4) :
    DifferentiableAt ℝ (fun w => GamV P w x y l) z := by
  unfold GamV
  exact DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
    ((diff_coordGamma P z (h.smooth z hz) (h.unit z hz) l i j).mul_const _).mul_const _

theorem dGamV_nat {z : C2} (hz : z ∈ U) (v x y : Fin 4 → ℝ) :
    dGamV P (A z) (M.mulVec v) (M.mulVec x) (M.mulVec y) = M.mulVec (dGamV P z v x y) := by
  funext l
  unfold dGamV
  have hd : DifferentiableAt ℝ (fun w => GamV P w (M.mulVec x) (M.mulVec y) l) (A z) :=
    diff_GamV h (h.mapsTo z hz) _ _ l
  rw [← h.A_evC, ← h.chain _ z hd]
  have hev : (fun w => GamV P (A w) (M.mulVec x) (M.mulVec y) l) =ᶠ[nhds z]
      fun w => ∑ k, M l k * GamV P w x y k := by
    filter_upwards [h.isOpen.mem_nhds hz] with w hw
    rw [h.GamV_nat hw]; rfl
  rw [hev.fderiv_eq]
  have hs : HasFDerivAt (fun w => ∑ k, M l k * GamV P w x y k)
      (∑ k, M l k • fderiv ℝ (fun w => GamV P w x y k) z) z :=
    HasFDerivAt.fun_sum fun k _ => ((diff_GamV h hz x y k).hasFDerivAt).const_mul _
  rw [hs.fderiv]
  simp [Matrix.mulVec, dotProduct]

theorem RmV_nat {z : C2} (hz : z ∈ U) (x y w : Fin 4 → ℝ) :
    RmV P (A z) (M.mulVec x) (M.mulVec y) (M.mulVec w) = M.mulVec (RmV P z x y w) := by
  funext l
  unfold RmV
  simp only [h.dGamV_nat hz, h.GamV_nat hz]
  simp [Matrix.mulVec, dotProduct, mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem dGamV_eq {z : C2} (hz : z ∈ U) (v x y : Fin 4 → ℝ) (l : Fin 4) :
    dGamV P z v x y l = ∑ i, ∑ j, ∑ k, v i * x j * y k *
      fderiv ℝ (fun w => coordGamma P w l j k) z (basis i) := by
  unfold dGamV GamV
  have hs : HasFDerivAt (fun w => ∑ j, ∑ k, coordGamma P w l j k * x j * y k)
      (∑ j, ∑ k, (x j * y k) • fderiv ℝ (fun w => coordGamma P w l j k) z) z := by
    refine HasFDerivAt.fun_sum fun j _ => HasFDerivAt.fun_sum fun k _ => ?_
    have := (((diff_coordGamma P z (h.smooth z hz) (h.unit z hz) l j k).hasFDerivAt).mul_const (x j)).mul_const (y k)
    refine this.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun w => ?_
    simp only [smul_apply, smul_eq_mul]; ring
  rw [hs.fderiv]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  simp only [evC, map_sum, map_smul, smul_eq_mul]
  simp only [Fin.sum_univ_four]
  ring

theorem coordRm_eq_RmV {z : C2} (hz : z ∈ U) (x y w : Fin 4 → ℝ) :
    coordRm P z x y w = RmV P z x y w := by
  funext l
  unfold coordRm RmV
  rw [h.dGamV_eq hz, h.dGamV_eq hz]
  simp only [coordRiem, GamV, Fin.sum_univ_four]
  ring

theorem coordRm_nat {z : C2} (hz : z ∈ U) (x y w : Fin 4 → ℝ) :
    coordRm P (A z) (M.mulVec x) (M.mulVec y) (M.mulVec w) = M.mulVec (coordRm P z x y w) := by
  rw [h.coordRm_eq_RmV (h.mapsTo z hz), h.coordRm_eq_RmV hz, h.RmV_nat hz]

end NatHyp

end EinsteinSmallDiameter.Construction.AHEndAux
