import EinsteinSmallDiameter.Existence.PairChartDefs
import EinsteinSmallDiameter.Existence.SymbolBridge
import EinsteinSmallDiameter.Existence.ChartSystemFactor
import EinsteinSmallDiameter.Existence.SpacesIntegralsAux
import EinsteinSmallDiameter.Existence.PairChartFactorAux1

/-!
# Pair bridge: the symbol of `𝔻̂` at `φ₀` in coordinates (helper of `PairChartFactor.lean`)

Real-valued stages of `pcs_bridge`: `topRatio` at `φ₀` as a pairing with `⋆`, the multiplier
`μ = d(ι_{v♯}ψ + fφ)` for the test pairs defining `symDH`, coefficients, integer model of
`PairChartFactorAux1.lean`.
-/

open Metric Set
open scoped NNReal ENNReal Manifold ContDiff RealInnerProductSpace
open Module exteriorPower TauCeti

namespace EinsteinSmallDiameter
namespace Existence
open G2 E7

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem pb_topRatio_std (top : Alt 7) : topRatio stdPhi top = -top (fun i => E7.e i) := by
  have h := sia_topRatio_frame (ContinuousLinearEquiv.refl ℝ E7) top
  have e1 : pullAlt ((ContinuousLinearEquiv.refl ℝ E7 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) stdPhi = stdPhi := by
    unfold pullAlt; ext v; rfl
  rw [e1] at h
  simpa using h

theorem pb_h3 : o7.volumeForm ((fun i : Fin (3 + 4) => e i) ∘ finCongr (show 7 = 3 + 4 from rfl)) = -1 := by
    rw [← vol_e_id]; congr 1

theorem pb_h2 (β : Alt 4): o7.formHodgeStar (deg7 (rfl : 3 + 4 = 7)) (o7.formHodgeStar (deg7 (rfl : 4 + 3 = 7)) β) = β := by
    rw [Orientation.formHodgeStar_formHodgeStar]
    norm_num

theorem pb_h1 (α : Alt 3) (β : Alt 4) : (ContinuousAlternatingMap.wedge α β) (fun i => e i) =
      - alternatingFormInner E7 3 α (o7.formHodgeStar (deg7 (rfl : 4 + 3 = 7)) β) := by
  have h1 := o7.wedge_formHodgeStar_apply (deg7 (rfl : 3 + 4 = 7)) α
    (o7.formHodgeStar (deg7 (rfl : 4 + 3 = 7)) β) (fun i => e i)
  rw [pb_h2, pb_h3] at h1
  rw [h1]; ring

theorem pb_top' (top : E7 [⋀^Fin (3 + 4)]→L[ℝ] ℝ) :
    topRatio stdPhi top = -top (fun i : Fin (3 + 4) => e i) := pb_topRatio_std top

theorem pb_topRatio_wedge (α : Alt 3) (β : Alt 4) :
    topRatio stdPhi (ContinuousAlternatingMap.wedge α β) =
      ∑ n : Fin 35, α (fun i => e (sbIdx3.t n i)) *
        o7.formHodgeStar (deg7 (rfl : 4 + 3 = 7)) β (fun i => e (sbIdx3.t n i)) := by
  rw [pb_top', pb_h1, neg_neg, sbIdx3.inner_sb]

theorem pb_Theta_std : Theta stdPhi = psi0 := by
  unfold Theta
  rw [stdPsi_eq_psi0]
  exact pullAlt_psi0_of_pullAlt_phi0 _ sb_frame_fix

theorem pb_symGw_std (i j : Fin 7) : symGw stdPhi i j = if i = j then 1 else 0 := by
  have hiso : ∀ v, ‖(frame stdPhi).symm v‖ = ‖v‖ := fun v =>
    norm_apply_of_pullAlt_phi0 _ sb_frame_symm_fix v
  have := fac_orth_sum (frame stdPhi).symm hiso (E7.coord i) (E7.coord j)
  show ∑ l, E7.coord i ((frame stdPhi).symm (E7.e l)) * E7.coord j ((frame stdPhi).symm (E7.e l)) = _
  rw [this]
  simp only [E7.coord_e]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- the vector with coordinates `v(eᵢ)` -/
noncomputable def pbVec (v : Alt 1) : E7 := ∑ i, v ![E7.e i] • E7.e i

theorem pb_pcSharp_std (v : Alt 1) : pcSharp stdPhi v = pbVec v := by
  unfold pcSharp pbVec
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp only [pb_symGw_std, ite_mul, one_mul, zero_mul]
  simp

/-- the 3-form `ι_{v♯}ψ + f φ` -/
noncomputable def pbOmega (x : Alt 1 × Alt 0) : Alt 3 :=
  psi0.curryLeft (pbVec x.1) + (x.2 ![]) • phi0

theorem pb_pbVec_smul (c : ℝ) (v : Alt 1) : pbVec (c • v) = c • pbVec v := by
  unfold pbVec
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [smul_smul]

theorem pb_mu (j : Fin 7) (x : Alt 1 × Alt 0) :
    atPoint (k := 4) (muGen (M := E7) (fun _ => stdPhi)
      (fun y => pcSharp (atPoint (k := 3) (fun _ : E7 => stdPhi) y)
        (atPoint (k := 1) (fun p : E7 => ((show EuclideanSpace ℝ (Fin 7) from p) j) • x.1) y))
      (fun y => (atPoint (k := 0) (fun p : E7 => ((show EuclideanSpace ℝ (Fin 7) from p) j) • x.2) y) ![])) 0 =
      csymAlt3 ((E7.coord j).smulRight (pbOmega x)) := by
  have hf : muGen (M := E7) (fun _ => stdPhi)
      (fun y => pcSharp (atPoint (k := 3) (fun _ : E7 => stdPhi) y)
        (atPoint (k := 1) (fun p : E7 => ((show EuclideanSpace ℝ (Fin 7) from p) j) • x.1) y))
      (fun y => (atPoint (k := 0) (fun p : E7 => ((show EuclideanSpace ℝ (Fin 7) from p) j) • x.2) y) ![]) =
      TauCeti.mextDeriv (show TauCeti.RoughForm 𝓘₇ E7 ℝ 3 from fun q : E7 => (E7.coord j q) • pbOmega x) := by
    unfold muGen
    congr 1
    funext y
    show (Theta stdPhi).curryLeft (pcSharp stdPhi (((show EuclideanSpace ℝ (Fin 7) from y) j) • x.1)) +
      (((show EuclideanSpace ℝ (Fin 7) from y) j) * x.2 ![]) • stdPhi = _
    rw [pb_pcSharp_std, pb_pbVec_smul, map_smul, pb_Theta_std]
    show _ • _ + _ = (E7.coord j y) • pbOmega x
    unfold pbOmega
    rw [smul_add, smul_smul, stdPhi_eq_phi0]
    rfl
  have hd : HasFDerivAt (fun q : E7 => (E7.coord j q) • pbOmega x) ((E7.coord j).smulRight (pbOmega x)) 0 :=
    (E7.coord j).hasFDerivAt.smul_const (pbOmega x)
  rw [hf]
  show TauCeti.mextDeriv (show TauCeti.RoughForm 𝓘₇ E7 ℝ 3 from fun q : E7 => (E7.coord j q) • pbOmega x) 0 = _
  rw [TauCeti.mextDeriv_eq_extDeriv]
  show csymAlt3 (fderiv ℝ (fun q : E7 => (E7.coord j q) • pbOmega x) 0) = _
  rw [hd.fderiv]

theorem pb_omega_coef (x : Alt 1 × Alt 0) (k : Fin 35) :
    pbOmega x (fun i => e (sbIdx3.t k i)) =
      ∑ b : Fin 7, x.1 ![E7.e b] * (pbPsid b k : ℝ) + x.2 ![] * (pbPhid k : ℝ) := by
  have h1 : ∀ b : Fin 7, (psi0.curryLeft (E7.e b)) (fun i => e (sbIdx3.t k i)) = (sbPsi b k : ℝ) := by
    intro b
    show iotaPsi b _ = _
    rw [sb_vec3, iotaPsi_e]; rfl
  have h2 : phi0 (fun i => e (sbIdx3.t k i)) = (sbPhi k : ℝ) := by rw [sb_vec3, phi0_e]; rfl
  unfold pbOmega pbVec
  simp only [map_sum, map_smul, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, h1, h2, pbPsi_eq, pbPhi_eq]

/-- real version of `pbE` -/
noncomputable def pbEr (j m : Fin 7) (c : Fin 35 → ℝ) : ℝ :=
  ∑ p : Fin 35, (pbUd m p : ℝ) *
    ∑ r : Fin 4, if pbT4 p r = j then (-1 : ℝ) ^ (r : ℕ) * c (pbSub p r) else 0

noncomputable def pbErL (j m : Fin 7) : (Fin 35 → ℝ) →ₗ[ℝ] ℝ where
  toFun := pbEr j m
  map_add' c d := by
    unfold pbEr
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp [mul_add]
  map_smul' a c := by
    unfold pbEr
    simp only [RingHom.id_apply, smul_eq_mul, Pi.smul_apply]
    have h : ∀ (p : Fin 35) (r : Fin 4), (if pbT4 p r = j then (-1 : ℝ) ^ (r : ℕ) * (a * c (pbSub p r)) else 0) =
        a * (if pbT4 p r = j then (-1 : ℝ) ^ (r : ℕ) * c (pbSub p r) else 0) := by
      intro p r; split_ifs <;> ring
    simp only [h, ← Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring

theorem pbEr_int (j m : Fin 7) (c : Fin 35 → ℤ) : pbEr j m (fun k => (c k : ℝ)) = (pbE j m c : ℝ) := by
  unfold pbEr pbE
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  rfl


theorem pb_row_core (j m : Fin 7) (x : Alt 1 × Alt 0) :
    topRatio stdPhi (ContinuousAlternatingMap.wedge (psi0.curryLeft (E7.e m))
      (csymAlt3 ((E7.coord j).smulRight (pbOmega x)))) =
      pbEr j m (fun k => pbOmega x (fun i => e (sbIdx3.t k i))) := by
  rw [pb_topRatio_wedge]
  set om := pbOmega x with hom
  set mu : Alt 4 := csymAlt3 ((E7.coord j).smulRight om) with hmudef
  have hα : ∀ n : Fin 35, (psi0.curryLeft (E7.e m)) (fun i => e (sbIdx3.t n i)) = (pbPsid m n : ℝ) := by
    intro n
    show iotaPsi m _ = _
    rw [sb_vec3, iotaPsi_e, ← pbPsi_eq]; rfl
  have hstar : ∀ n : Fin 35, o7.formHodgeStar (deg7 (rfl : 4 + 3 = 7)) mu (fun i => e (sbIdx3.t n i)) =
      ∑ p : Fin 35, (pbSgd p n : ℝ) * mu (fun i => e (sbIdx4.t p i)) := by
    intro n
    rw [sbIdx4.star_sg sbIdx3 (rfl : 4 + 3 = 7) mu n]
    refine Finset.sum_congr rfl fun p _ => ?_
    show (pbSg43 p n : ℝ) * _ = _
    rw [pbSg_eq]
  have hmu : ∀ p : Fin 35, mu (fun i => e (sbIdx4.t p i)) =
      ∑ r : Fin 4, if pbT4 p r = j then (-1 : ℝ) ^ (r : ℕ) * om (fun i => e (sbIdx3.t (pbSub p r) i)) else 0 := by
    intro p
    have h := sbIdx3.dAlt_sub sbIdx4 sbSub34 sbSub34_spec j om p
    rw [hmudef]
    show ContinuousAlternatingMap.alternatizeUncurryFin _ _ = _
    rw [h]
    simp only [pbT4_eq, pbSub_eq]
  simp only [hα, hstar, hmu]
  unfold pbEr
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hU : (pbUd m p : ℝ) = ∑ n : Fin 35, (pbPsid m n : ℝ) * (pbSgd p n : ℝ) := by
    rw [← pbU_eq]; unfold pbU; push_cast; rfl
  rw [hU]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun n _ => ?_
  ring

theorem pb_E_psi (j m b : Fin 7) : pbE j m (pbPsid b) = 2 * phiC m j b := by
  fin_cases j
  · exact pbE_psi_0 m b
  · exact pbE_psi_1 m b
  · exact pbE_psi_2 m b
  · exact pbE_psi_3 m b
  · exact pbE_psi_4 m b
  · exact pbE_psi_5 m b
  · exact pbE_psi_6 m b

theorem pb_E_phi (j m : Fin 7) : pbE j m pbPhid = if m = j then -4 else 0 := by
  fin_cases j
  · exact pbE_phi_0 m
  · exact pbE_phi_1 m
  · exact pbE_phi_2 m
  · exact pbE_phi_3 m
  · exact pbE_phi_4 m
  · exact pbE_phi_5 m
  · exact pbE_phi_6 m

/-- **Row `m < 7` of the symbol at `φ₀`**: `topRatio (ι_mψ ∧ d(x^j ω)) = ∑_b 2φ(m,j,b) v_b − 4δ_{mj} f`. -/
theorem pb_row (j m : Fin 7) (x : Alt 1 × Alt 0) :
    topRatio stdPhi (ContinuousAlternatingMap.wedge (psi0.curryLeft (E7.e m))
      (csymAlt3 ((E7.coord j).smulRight (pbOmega x)))) =
      ∑ b : Fin 7, x.1 ![E7.e b] * ((2 * phiC m j b : ℤ) : ℝ) +
        x.2 ![] * (((if m = j then -4 else 0 : ℤ)) : ℝ) := by
  rw [pb_row_core]
  have hf : (fun k : Fin 35 => pbOmega x (fun i => e (sbIdx3.t k i))) =
      ∑ b : Fin 7, x.1 ![E7.e b] • (fun k : Fin 35 => (pbPsid b k : ℝ)) +
        (x.2 ![]) • (fun k : Fin 35 => (pbPhid k : ℝ)) := by
    funext k
    rw [pb_omega_coef]
    simp [Finset.sum_apply]
  rw [hf]
  show pbErL j m _ = _
  simp only [map_add, map_sum, map_smul]
  have e1 : ∀ b : Fin 7, pbErL j m (fun k => (pbPsid b k : ℝ)) = ((2 * phiC m j b : ℤ) : ℝ) := by
    intro b
    have h := pbEr_int j m (pbPsid b)
    rw [pb_E_psi] at h
    exact h
  have e2 : pbErL j m (fun k => (pbPhid k : ℝ)) = (((if m = j then -4 else 0 : ℤ)) : ℝ) := by
    have h := pbEr_int j m pbPhid
    rw [pb_E_phi] at h
    exact h
  simp only [e1, e2, smul_eq_mul]

end Existence
end EinsteinSmallDiameter
