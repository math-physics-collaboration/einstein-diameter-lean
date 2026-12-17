import EinsteinSmallDiameter.Approx.CurvatureClosedAux6
import TauCeti.Analysis.InnerProductSpace.Harmonic.Dilation

/-!
# S2a: `d𝖺_b = ⋆_X dH^ch`

Differentiation under `∫₀^{X²}` (`intervalIntegral.hasFDerivAt_integral_of_contDiffOn`), `Δ H^ch = 0` off the axis
(`arrayPot` harmonic, `log ρ` harmonic in the plane), evenness of `H^ch` in `z`, and the fundamental theorem of calculus.
-/

open scoped ContDiff Manifold Topology InnerProductSpace
namespace EinsteinSmallDiameter
namespace Approx
namespace Curv
namespace CD
open Construction Nil Curv.CS InnerProductSpace Laplacian

/-- `ℝ³` of the array potential. -/
abbrev E3a := Assembly.Potentials.E3

/-- the `i`-th unit vector of `E3a`. -/
noncomputable abbrev ev3 (i : Fin 3) : E3a := EuclideanSpace.single i (1 : ℝ)

lemma differentiableAt_fderiv_apply {f : E3a → ℝ} {Z : E3a} (hf : ContDiffAt ℝ ∞ f Z) (v : E3a) :
    DifferentiableAt ℝ (fun Z' => fderiv ℝ f Z' v) Z :=
  ((hf.fderiv_right (m := 1) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)

lemma fderiv_fderiv_apply {f : E3a → ℝ} {Z : E3a} (hf : ContDiffAt ℝ ∞ f Z) (v e : E3a) :
    fderiv ℝ (fun Z' => fderiv ℝ f Z' v) Z e = fderiv ℝ (fderiv ℝ f) Z e v := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) Z :=
    (hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  rw [fderiv_clm_apply h1 (differentiableAt_const v)]
  simp

/-- the scaled array potential has zero second-derivative sum at axis-free points. -/
lemma lap_arrayPot_scaled (c : ℝ) (hc : c ≠ 0) {Z : E3a} (hZ : Z 0 ^ 2 + Z 1 ^ 2 ≠ 0) :
    ∑ i : Fin 3, fderiv ℝ (fun Z' => fderiv ℝ (fun X => Assembly.Potentials.arrayPot (c • X)) Z' (ev3 i)) Z (ev3 i) = 0 := by
  have hZ' : (c • Z) 0 ^ 2 + (c • Z) 1 ^ 2 ≠ 0 := by
    simp only [PiLp.smul_apply, smul_eq_mul]
    have : (c * Z 0) ^ 2 + (c * Z 1) ^ 2 = c ^ 2 * (Z 0 ^ 2 + Z 1 ^ 2) := by ring
    rw [this]; positivity
  have hH : HarmonicAt (fun X => Assembly.Potentials.arrayPot (c • X)) Z :=
    (TauCeti.harmonicAt_comp_smul_right_iff c hc).2 (Assembly.Potentials.harmonicOnNhd_arrayPot _ (notMem_charges hZ'))
  have hcd : ContDiffAt ℝ ∞ (fun X => Assembly.Potentials.arrayPot (c • X)) Z :=
    (contDiffAt_arrayPot (notMem_charges hZ')).comp Z (contDiff_const_smul c).contDiffAt
  have h0 := hH.2.self_of_nhds
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)] at h0
  simp only [Pi.zero_apply, iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply] at h0
  simp only [fderiv_fderiv_apply hcd]
  simpa using h0

/-- `u(X) = ((cX⁰)²+(cX¹)²)/16`. -/
noncomputable def uF (c : ℝ) (X : E3a) : ℝ := ((c * X 0) ^ 2 + (c * X 1) ^ 2) / 16

lemma hasFDerivAt_uF (c : ℝ) (Z : E3a) :
    HasFDerivAt (uF c) ((c ^ 2 / 8 * Z 0) • (EuclideanSpace.proj 0 : E3a →L[ℝ] ℝ) +
      (c ^ 2 / 8 * Z 1) • (EuclideanSpace.proj 1 : E3a →L[ℝ] ℝ)) Z := by
  have h0 : HasFDerivAt (fun X : E3a => X 0) (EuclideanSpace.proj 0 : E3a →L[ℝ] ℝ) Z :=
    (EuclideanSpace.proj 0 : E3a →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun X : E3a => X 1) (EuclideanSpace.proj 1 : E3a →L[ℝ] ℝ) Z :=
    (EuclideanSpace.proj 1 : E3a →L[ℝ] ℝ).hasFDerivAt
  have := (((h0.const_mul c).pow 2).add ((h1.const_mul c).pow 2)).const_mul (1 / 16 : ℝ)
  convert this using 1
  · funext X; simp [uF]; ring
  · ext v
    simp
    ring

lemma fderiv_uF (c : ℝ) (Z v : E3a) :
    fderiv ℝ (uF c) Z v = c ^ 2 / 8 * (Z 0 * v 0 + Z 1 * v 1) := by
  rw [(hasFDerivAt_uF c Z).fderiv]
  simp
  ring

lemma fderiv_logu (c : ℝ) {Z : E3a} (hu : uF c Z ≠ 0) (v : E3a) :
    fderiv ℝ (fun X => Real.log (uF c X)) Z v = (uF c Z)⁻¹ * (c ^ 2 / 8 * (Z 0 * v 0 + Z 1 * v 1)) := by
  rw [fderiv.log (hasFDerivAt_uF c Z).differentiableAt hu]
  simp [fderiv_uF]

lemma lap_logu (c : ℝ) (hc : c ≠ 0) {Z : E3a} (hZ : Z 0 ^ 2 + Z 1 ^ 2 ≠ 0) :
    ∑ i : Fin 3, fderiv ℝ (fun Z' => fderiv ℝ (fun X => Real.log (uF c X)) Z' (ev3 i)) Z (ev3 i) = 0 := by
  have hne : ∀ Z' : E3a, Z' 0 ^ 2 + Z' 1 ^ 2 ≠ 0 → uF c Z' ≠ 0 := by
    intro Z' h
    unfold uF
    have : (c * Z' 0) ^ 2 + (c * Z' 1) ^ 2 = c ^ 2 * (Z' 0 ^ 2 + Z' 1 ^ 2) := by ring
    rw [this]; positivity
  have hev : ∀ v : E3a, (fun Z' : E3a => fderiv ℝ (fun X => Real.log (uF c X)) Z' v) =ᶠ[nhds Z]
      fun Z' => (uF c Z')⁻¹ * (c ^ 2 / 8 * (Z' 0 * v 0 + Z' 1 * v 1)) := by
    intro v
    filter_upwards [isOpen_axisFree.mem_nhds hZ] with Z' hZ'
    exact fderiv_logu c (hne Z' hZ') _
  have hu0 := hne Z hZ
  have hinv : HasFDerivAt (fun Z' => (uF c Z')⁻¹) (-(uF c Z ^ 2)⁻¹ • fderiv ℝ (uF c) Z) Z :=
    (hasDerivAt_inv hu0).comp_hasFDerivAt Z (hasFDerivAt_uF c Z).differentiableAt.hasFDerivAt
  have hlin : ∀ v : E3a, HasFDerivAt (fun Z' : E3a => c ^ 2 / 8 * (Z' 0 * v 0 + Z' 1 * v 1))
      ((c ^ 2 / 8 * v 0) • (EuclideanSpace.proj 0 : E3a →L[ℝ] ℝ) +
        (c ^ 2 / 8 * v 1) • (EuclideanSpace.proj 1 : E3a →L[ℝ] ℝ)) Z := by
    intro v
    have h0 : HasFDerivAt (fun X : E3a => X 0) (EuclideanSpace.proj 0 : E3a →L[ℝ] ℝ) Z :=
      (EuclideanSpace.proj 0 : E3a →L[ℝ] ℝ).hasFDerivAt
    have h1 : HasFDerivAt (fun X : E3a => X 1) (EuclideanSpace.proj 1 : E3a →L[ℝ] ℝ) Z :=
      (EuclideanSpace.proj 1 : E3a →L[ℝ] ℝ).hasFDerivAt
    have := (((h0.mul_const (v 0)).add (h1.mul_const (v 1))).const_mul (c ^ 2 / 8))
    convert this using 1
    ext v
    simp
    try ring
  have hprod : ∀ v e : E3a,
      fderiv ℝ (fun Z' => fderiv ℝ (fun X => Real.log (uF c X)) Z' v) Z e =
      (-(uF c Z ^ 2)⁻¹ * (c ^ 2 / 8 * (Z 0 * e 0 + Z 1 * e 1))) *
          (c ^ 2 / 8 * (Z 0 * v 0 + Z 1 * v 1)) +
        (uF c Z)⁻¹ * ((c ^ 2 / 8 * v 0) * e 0 + (c ^ 2 / 8 * v 1) * e 1) := by
    intro v e
    rw [(hev v).fderiv_eq]
    have hp : HasFDerivAt (fun Z' => (uF c Z')⁻¹ * (c ^ 2 / 8 * (Z' 0 * v 0 + Z' 1 * v 1))) _ Z :=
      hinv.mul (hlin v)
    rw [hp.fderiv]
    simp [fderiv_uF]
    ring
  simp only [hprod, Fin.sum_univ_three]
  have h2 : uF c Z = c ^ 2 * (Z 0 ^ 2 + Z 1 ^ 2) / 16 := by unfold uF; ring
  rw [h2]
  simp [ev3]
  field_simp
  ring

lemma hCh_eq (P : Params) : hCh P = fun X : E3a =>
    Scales.ε P * Assembly.Potentials.arrayPot ((1 / P.LT) • X) - Scales.ε P * Real.log (uF (1 / P.LT) X) -
      Scales.ε P * (2 * Real.eulerMascheroniConstant) := by
  funext X
  unfold hCh osc uF
  have hs : 0 ≤ ((1 / P.LT) • X) 0 ^ 2 + ((1 / P.LT) • X) 1 ^ 2 := by positivity
  have h1 : (Assembly.Potentials.rhoAx ((1 / P.LT) • X) / 4) ^ 2 = (((1 / P.LT) * X 0) ^ 2 + ((1 / P.LT) * X 1) ^ 2) / 16 := by
    rw [div_pow, Assembly.Potentials.rho_sq]
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  have h2 := Real.log_pow (n := 2) (Assembly.Potentials.rhoAx ((1 / P.LT) • X) / 4)
  rw [h1] at h2
  push_cast at h2
  rw [← h2]
  ring

lemma lap_hCh (P : Params) {Z : E3a} (hZ : Z 0 ^ 2 + Z 1 ^ 2 ≠ 0) :
    ∑ i : Fin 3, fderiv ℝ (fun Z' => fderiv ℝ (hCh P) Z' (ev3 i)) Z (ev3 i) = 0 := by
  have hT := P.LT_pos
  have hc : (1 / P.LT) ≠ 0 := by positivity
  set c := 1 / P.LT with hcdef
  have hu : uF c Z ≠ 0 := by
    unfold uF
    have : (c * Z 0) ^ 2 + (c * Z 1) ^ 2 = c ^ 2 * (Z 0 ^ 2 + Z 1 ^ 2) := by ring
    rw [this]; positivity
  have hZ' : (c • Z) 0 ^ 2 + (c • Z) 1 ^ 2 ≠ 0 := by
    simp only [PiLp.smul_apply, smul_eq_mul]
    have : (c * Z 0) ^ 2 + (c * Z 1) ^ 2 = c ^ 2 * (Z 0 ^ 2 + Z 1 ^ 2) := by ring
    rw [this]; positivity
  have hcdA : ContDiffAt ℝ ∞ (fun X : E3a => Assembly.Potentials.arrayPot (c • X)) Z :=
    (contDiffAt_arrayPot (notMem_charges hZ')).comp Z (contDiff_const_smul c).contDiffAt
  have huc : ContDiff ℝ ∞ (uF c) := by
    unfold uF
    exact ((((contDiff_const.mul (contDiff_coord3 0)).pow 2).add ((contDiff_const.mul (contDiff_coord3 1)).pow 2)).div_const 16)
  have hcdL : ContDiffAt ℝ ∞ (fun X : E3a => Real.log (uF c X)) Z := huc.contDiffAt.log hu
  have hfun := hCh_eq P
  rw [← hcdef] at hfun
  have hev : ∀ v : E3a, (fun Z' : E3a => fderiv ℝ (hCh P) Z' v) =ᶠ[nhds Z]
      fun Z' => Scales.ε P * fderiv ℝ (fun X : E3a => Assembly.Potentials.arrayPot (c • X)) Z' v -
        Scales.ε P * fderiv ℝ (fun X : E3a => Real.log (uF c X)) Z' v := by
    intro v
    filter_upwards [isOpen_axisFree.mem_nhds hZ] with Z' hZ1
    have hZ1' : (c • Z') 0 ^ 2 + (c • Z') 1 ^ 2 ≠ 0 := by
      simp only [PiLp.smul_apply, smul_eq_mul]
      have : (c * Z' 0) ^ 2 + (c * Z' 1) ^ 2 = c ^ 2 * (Z' 0 ^ 2 + Z' 1 ^ 2) := by ring
      rw [this]; positivity
    have hu1 : uF c Z' ≠ 0 := by
      unfold uF
      have : (c * Z' 0) ^ 2 + (c * Z' 1) ^ 2 = c ^ 2 * (Z' 0 ^ 2 + Z' 1 ^ 2) := by ring
      rw [this]; positivity
    have hA1 : DifferentiableAt ℝ (fun X : E3a => Assembly.Potentials.arrayPot (c • X)) Z' :=
      (((contDiffAt_arrayPot (notMem_charges hZ1')).comp Z' (contDiff_const_smul c).contDiffAt)).differentiableAt (by simp)
    have hL1 : DifferentiableAt ℝ (fun X : E3a => Real.log (uF c X)) Z' :=
      (huc.contDiffAt.log hu1).differentiableAt (by simp)
    rw [hfun]
    rw [fderiv_sub_const, fderiv_fun_sub (hA1.const_mul _) (hL1.const_mul _), fderiv_const_mul hA1, fderiv_const_mul hL1]
    simp
  have hD : ∀ v e : E3a, fderiv ℝ (fun Z' => fderiv ℝ (hCh P) Z' v) Z e =
      Scales.ε P * fderiv ℝ (fun Z' => fderiv ℝ (fun X : E3a => Assembly.Potentials.arrayPot (c • X)) Z' v) Z e -
        Scales.ε P * fderiv ℝ (fun Z' => fderiv ℝ (fun X : E3a => Real.log (uF c X)) Z' v) Z e := by
    intro v e
    rw [(hev v).fderiv_eq]
    rw [fderiv_fun_sub ((differentiableAt_fderiv_apply hcdA v).const_mul _)
      ((differentiableAt_fderiv_apply hcdL v).const_mul _),
      fderiv_const_mul (differentiableAt_fderiv_apply hcdA v), fderiv_const_mul (differentiableAt_fderiv_apply hcdL v)]
    simp
  simp only [hD, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [lap_arrayPot_scaled c hc hZ, lap_logu c hc hZ]
  ring

/-- `mk3 a b t = mk3 a b 0 + t e₂`. -/
lemma mk3_eq_add (a b t : ℝ) : mk3 a b t = mk3 a b 0 + t • ev3 2 := by
  ext j; fin_cases j <;> simp [mk3, ev3]

lemma mk3_self (Y : E3a) : mk3 (Y 0) (Y 1) (Y 2) = Y := by
  ext j; fin_cases j <;> simp [mk3]

lemma mk3_add_smul (Y : E3a) (i : Fin 3) (hi : i ≠ 2) (s t : ℝ) :
    mk3 ((Y + s • ev3 i) 0) ((Y + s • ev3 i) 1) t = mk3 (Y 0) (Y 1) t + s • ev3 i := by
  ext j; fin_cases i <;> fin_cases j <;> simp [mk3, ev3] <;> simp_all

lemma axisFree_mk3 {a b : ℝ} (h : a ^ 2 + b ^ 2 ≠ 0) (t : ℝ) : (mk3 a b t) 0 ^ 2 + (mk3 a b t) 1 ^ 2 ≠ 0 := by
  simpa [mk3] using h

lemma hasDerivAt_mk3 (a b t : ℝ) : HasDerivAt (fun t => mk3 a b t) (ev3 2) t := by
  have : (fun t => mk3 a b t) = fun t => mk3 a b 0 + t • ev3 2 := funext fun t => mk3_eq_add a b t
  rw [this]
  simpa using ((hasDerivAt_id t).smul_const (ev3 2)).const_add (mk3 a b 0)

lemma continuous_mk3_line (a b : ℝ) : Continuous (fun t => mk3 a b t) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_mk3 a b t).continuousAt

/-- `H^ch` is even in `z`. -/
lemma hCh_even (P : Params) (a b t : ℝ) : hCh P (mk3 a b (-t)) = hCh P (mk3 a b t) := by
  unfold hCh
  have h := fa_osc_congr ((1 / P.LT) • mk3 a b (-t)) ((1 / P.LT) • mk3 a b t) (by simp [mk3]) (by simp [mk3]) 0
    (Or.inr (by simp [mk3]))
  rw [h]

/-- `∂_z H^ch (a,b,0) = 0`. -/
lemma fderiv_hCh_zero (P : Params) {a b : ℝ} (h : a ^ 2 + b ^ 2 ≠ 0) :
    fderiv ℝ (hCh P) (mk3 a b 0) (ev3 2) = 0 := by
  have hd : ∀ t, HasDerivAt (fun t => hCh P (mk3 a b t)) (fderiv ℝ (hCh P) (mk3 a b t) (ev3 2)) t := fun t =>
    ((contDiffAt_hCh P (axisFree_mk3 h t)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_mk3 a b t)
  have h1 := deriv_comp_neg (fun t => hCh P (mk3 a b t)) (0 : ℝ)
  simp only [hCh_even, neg_zero] at h1
  rw [(hd 0).deriv] at h1
  linarith

lemma contDiffAt_Fv (P : Params) (v : E3a) {Z : E3a} (hZ : Z 0 ^ 2 + Z 1 ^ 2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun Z' => fderiv ℝ (hCh P) Z' v) Z :=
  (contDiffOn_fderiv_hCh P v).contDiffAt (isOpen_axisFree.mem_nhds hZ)

lemma continuous_Fv_line (P : Params) (v : E3a) {a b : ℝ} (h : a ^ 2 + b ^ 2 ≠ 0) :
    Continuous (fun t => fderiv ℝ (hCh P) (mk3 a b t) v) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  have hF := contDiffAt_Fv P v (axisFree_mk3 h t)
  exact hF.continuousAt.comp (continuous_mk3_line a b).continuousAt

lemma continuous_D2_line (P : Params) (v e : E3a) {a b : ℝ} (h : a ^ 2 + b ^ 2 ≠ 0) :
    Continuous (fun t => fderiv ℝ (fun Z => fderiv ℝ (hCh P) Z v) (mk3 a b t) e) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  have hF := contDiffAt_Fv P v (axisFree_mk3 h t)
  have h1 : ContinuousAt (fderiv ℝ (fun Z => fderiv ℝ (hCh P) Z v)) (mk3 a b t) :=
    (hF.fderiv_right (m := 0) (by simp)).continuousAt
  exact (h1.clm_apply continuousAt_const).comp (continuous_mk3_line a b).continuousAt

lemma hasDerivAt_Fv_line (P : Params) (v : E3a) {a b : ℝ} (h : a ^ 2 + b ^ 2 ≠ 0) (t : ℝ) :
    HasDerivAt (fun t => fderiv ℝ (hCh P) (mk3 a b t) v)
      (fderiv ℝ (fun Z => fderiv ℝ (hCh P) Z v) (mk3 a b t) (ev3 2)) t :=
  (((contDiffAt_Fv P v (axisFree_mk3 h t)).differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt t
    (hasDerivAt_mk3 a b t)

lemma integral_D2_zz (P : Params) {a b : ℝ} (h : a ^ 2 + b ^ 2 ≠ 0) (c : ℝ) :
    ∫ t in (0 : ℝ)..c, fderiv ℝ (fun Z => fderiv ℝ (hCh P) Z (ev3 2)) (mk3 a b t) (ev3 2) =
      fderiv ℝ (hCh P) (mk3 a b c) (ev3 2) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_Fv_line P (ev3 2) h t)
    ((continuous_D2_line P (ev3 2) (ev3 2) h).intervalIntegrable _ _), fderiv_hCh_zero P h]
  ring

lemma differentiableAt_aInt (P : Params) (v : E3a) {Y : E3a} (hY : Y 0 ^ 2 + Y 1 ^ 2 ≠ 0) :
    DifferentiableAt ℝ (aInt P v) Y :=
  ((contDiffOn_aInt P v).contDiffAt (isOpen_axisFree.mem_nhds hY)).differentiableAt (by simp)

lemma hasDerivAt_line (Y : E3a) (i : Fin 3) : HasDerivAt (fun s : ℝ => Y + s • ev3 i) (ev3 i) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ev3 i)).const_add Y

/-- directional derivative via a line. -/
lemma fderiv_eq_of_hasDerivAt_line {g : E3a → ℝ} {Y : E3a} (hg : DifferentiableAt ℝ g Y) (i : Fin 3) {d : ℝ}
    (h : HasDerivAt (fun s : ℝ => g (Y + s • ev3 i)) d 0) : fderiv ℝ g Y (ev3 i) = d := by
  have hd2 : HasFDerivAt g (fderiv ℝ g Y) (Y + (0 : ℝ) • ev3 i) := by simpa using hg.hasFDerivAt
  have h1 := hd2.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line Y i)
  exact h1.unique h

/-- `∂_z` of the primitive. -/
lemma fderiv_aInt_z (P : Params) (v : E3a) {Y : E3a} (hY : Y 0 ^ 2 + Y 1 ^ 2 ≠ 0) :
    fderiv ℝ (aInt P v) Y (ev3 2) = fderiv ℝ (hCh P) Y v := by
  refine fderiv_eq_of_hasDerivAt_line (differentiableAt_aInt P v hY) 2 ?_
  have hc := continuous_Fv_line P v hY
  have h1 : HasDerivAt (fun u : ℝ => ∫ t in (0 : ℝ)..u, fderiv ℝ (hCh P) (mk3 (Y 0) (Y 1) t) v)
      (fderiv ℝ (hCh P) (mk3 (Y 0) (Y 1) (Y 2)) v) (Y 2) :=
    (hc.integral_hasStrictDerivAt 0 (Y 2)).hasDerivAt
  have h1' : HasDerivAt (fun u : ℝ => ∫ t in (0 : ℝ)..u, fderiv ℝ (hCh P) (mk3 (Y 0) (Y 1) t) v)
      (fderiv ℝ (hCh P) (mk3 (Y 0) (Y 1) (Y 2)) v) (Y 2 + 0) := by simpa using h1
  have h2 := h1'.comp_const_add (Y 2) 0
  rw [mk3_self] at h2
  convert h2 using 1
  funext s
  simp [aInt]

lemma add_smul_two (Y : E3a) (i : Fin 3) (hi : i ≠ 2) (s : ℝ) : (Y + s • ev3 i) 2 = Y 2 := by
  fin_cases i <;> simp [ev3] at hi ⊢

/-- `∂_i` (`i = x⁴,x⁵`) of the primitive: differentiation under the integral. -/
lemma fderiv_aInt_xy (P : Params) (v : E3a) {Y : E3a} (hY : Y 0 ^ 2 + Y 1 ^ 2 ≠ 0) (i : Fin 3) (hi : i ≠ 2) :
    fderiv ℝ (aInt P v) Y (ev3 i) =
      ∫ t in (0 : ℝ)..(Y 2), fderiv ℝ (fun Z => fderiv ℝ (hCh P) Z v) (mk3 (Y 0) (Y 1) t) (ev3 i) := by
  refine fderiv_eq_of_hasDerivAt_line (differentiableAt_aInt P v hY) i ?_
  set f : ℝ → ℝ → ℝ := fun s t => fderiv ℝ (hCh P) (mk3 (Y 0) (Y 1) t + s • ev3 i) v with hf
  have hfun : (fun s : ℝ => aInt P v (Y + s • ev3 i)) = fun s => ∫ t in (0 : ℝ)..(Y 2), f s t := by
    funext s
    simp only [aInt, add_smul_two Y i hi, hf, mk3_add_smul Y i hi]
  rw [hfun]
  set u : Set ℝ := {s : ℝ | ((Y + s • ev3 i) 0) ^ 2 + ((Y + s • ev3 i) 1) ^ 2 ≠ 0} with hu
  have hu_open : IsOpen u := by
    refine isOpen_ne_fun ?_ continuous_const
    fun_prop
  have hu0 : u ∈ nhds (0 : ℝ) := hu_open.mem_nhds (by simpa [hu] using hY)
  have hmap : ContDiff ℝ ∞ (fun p : ℝ × ℝ => mk3 (Y 0) (Y 1) p.2 + p.1 • ev3 i) := by
    have : (fun p : ℝ × ℝ => mk3 (Y 0) (Y 1) p.2 + p.1 • ev3 i) =
        fun p : ℝ × ℝ => mk3 (Y 0) (Y 1) 0 + p.2 • ev3 2 + p.1 • ev3 i :=
      funext fun p => by rw [mk3_eq_add (Y 0) (Y 1) p.2]
    rw [this]
    fun_prop
  have hcd : ContDiffOn ℝ 1 (Function.uncurry f) (u ×ˢ Set.uIcc (0 : ℝ) (Y 2)) := by
    have h := (contDiffOn_fderiv_hCh P v).comp hmap.contDiffOn
      (s := u ×ˢ Set.uIcc (0 : ℝ) (Y 2))
      (fun p hp => by
        have := hp.1
        simp only [hu, Set.mem_setOf_eq] at this
        have e := mk3_add_smul Y i hi p.1 p.2
        show (mk3 (Y 0) (Y 1) p.2 + p.1 • ev3 i) 0 ^ 2 + (mk3 (Y 0) (Y 1) p.2 + p.1 • ev3 i) 1 ^ 2 ≠ 0
        rw [← e]
        exact axisFree_mk3 this p.2)
    exact (h.of_le (by exact_mod_cast le_top))
  have hF := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume) hu0 hcd
  have hg : ∀ t, fderiv ℝ (fun s => f s t) 0 =
      (fderiv ℝ (fun Z => fderiv ℝ (hCh P) Z v) (mk3 (Y 0) (Y 1) t) (ev3 i)) • (1 : ℝ →L[ℝ] ℝ) := by
    intro t
    have hZ := axisFree_mk3 hY t
    have hd : DifferentiableAt ℝ (fun Z => fderiv ℝ (hCh P) Z v) (mk3 (Y 0) (Y 1) t) :=
      (contDiffAt_Fv P v hZ).differentiableAt (by simp)
    have hd2 : HasFDerivAt (fun Z => fderiv ℝ (hCh P) Z v) (fderiv ℝ (fun Z => fderiv ℝ (hCh P) Z v) (mk3 (Y 0) (Y 1) t))
        (mk3 (Y 0) (Y 1) t + (0 : ℝ) • ev3 i) := by simpa using hd.hasFDerivAt
    have h1 := hd2.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line (mk3 (Y 0) (Y 1) t) i)
    have h2 : HasDerivAt (fun s => f s t) (fderiv ℝ (fun Z => fderiv ℝ (hCh P) Z v) (mk3 (Y 0) (Y 1) t) (ev3 i)) 0 := h1
    rw [h2.hasFDerivAt.fderiv]
    ext; simp
  have hd := hF.hasDerivAt
  simp only [hg] at hd
  rw [intervalIntegral.integral_smul_const] at hd
  simpa using hd

/-- `∂₄A₍e₄₎ + ∂₅A₍e₅₎ = −∂_z H^ch` (Laplace, `∂_zH^ch(·,·,0) = 0`). -/
lemma fderiv_aInt_div (P : Params) {Y : E3a} (hY : Y 0 ^ 2 + Y 1 ^ 2 ≠ 0) :
    fderiv ℝ (aInt P (ev3 0)) Y (ev3 0) + fderiv ℝ (aInt P (ev3 1)) Y (ev3 1) =
      - fderiv ℝ (hCh P) Y (ev3 2) := by
  rw [fderiv_aInt_xy P _ hY 0 (by decide), fderiv_aInt_xy P _ hY 1 (by decide),
    ← intervalIntegral.integral_add ((continuous_D2_line P _ _ hY).intervalIntegrable _ _)
      ((continuous_D2_line P _ _ hY).intervalIntegrable _ _)]
  have hpt : ∀ t : ℝ, fderiv ℝ (fun Z => fderiv ℝ (hCh P) Z (ev3 0)) (mk3 (Y 0) (Y 1) t) (ev3 0) +
      fderiv ℝ (fun Z => fderiv ℝ (hCh P) Z (ev3 1)) (mk3 (Y 0) (Y 1) t) (ev3 1) =
      - fderiv ℝ (fun Z => fderiv ℝ (hCh P) Z (ev3 2)) (mk3 (Y 0) (Y 1) t) (ev3 2) := by
    intro t
    have := lap_hCh P (axisFree_mk3 hY t)
    rw [Fin.sum_univ_three] at this
    linarith
  simp only [hpt]
  rw [intervalIntegral.integral_neg, integral_D2_zz P hY, mk3_self]

lemma hX_diff (P : Params) (mn : ℤ × ℤ) (z : E6) :
    DifferentiableAt ℝ (fun w : E6 => Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm w)) z :=
  (contDiff_Xarr P (2 * mn.1) (2 * mn.2)).contDiffAt.differentiableAt (by simp)

lemma fderiv_Xarr_apply (P : Params) (mn : ℤ × ℤ) (z a : E6) (j : Fin 3) :
    (fderiv ℝ (fun w : E6 => Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm w)) z a) j =
      dH (Xc P mn j) (toE6.symm z) a := by
  have hX := hX_diff P mn z
  have h1 : fderiv ℝ (fun w : E6 => (Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm w)) j) z =
      (EuclideanSpace.proj j : E3a →L[ℝ] ℝ).comp (fderiv ℝ (fun w : E6 => Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm w)) z) :=
    ((EuclideanSpace.proj j : E3a →L[ℝ] ℝ).hasFDerivAt.comp z hX.hasFDerivAt).fderiv
  simp only [dH, Equiv.apply_symm_apply]
  have e : (Xc P mn j ∘ toE6.symm) = fun w => (Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm w)) j := rfl
  rw [e, h1]
  rfl

lemma clm_E3 (L : E3a →L[ℝ] ℝ) (V : E3a) :
    L V = V 0 * L (ev3 0) + V 1 * L (ev3 1) + V 2 * L (ev3 2) := by
  have hVd : V = V 0 • ev3 0 + V 1 • ev3 1 + V 2 • ev3 2 := by
    ext j; fin_cases j <;> simp [ev3]
  conv_lhs => rw [hVd]
  simp only [map_add, map_smul, smul_eq_mul]

lemma fderiv_aInt_X (P : Params) (mn : ℤ × ℤ) (v : E3a) (z a : E6)
    (hz : (Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm z)) 0 ^ 2 + (Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm z)) 1 ^ 2 ≠ 0) :
    fderiv ℝ (fun w : E6 => aInt P v (Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm w))) z a =
      dH (Xc P mn 0) (toE6.symm z) a * fderiv ℝ (aInt P v) (Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm z)) (ev3 0) +
      dH (Xc P mn 1) (toE6.symm z) a * fderiv ℝ (aInt P v) (Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm z)) (ev3 1) +
      dH (Xc P mn 2) (toE6.symm z) a * fderiv ℝ (aInt P v) (Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm z)) (ev3 2) := by
  have hX := hX_diff P mn z
  have hA := differentiableAt_aInt P v hz
  have hcomp : HasFDerivAt (fun w : E6 => aInt P v (Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm w)))
      ((fderiv ℝ (aInt P v) (Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm z))).comp
        (fderiv ℝ (fun w : E6 => Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm w)) z)) z :=
    HasFDerivAt.comp (g := aInt P v) (f := fun w : E6 => Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm w)) z
      hA.hasFDerivAt hX.hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, clm_E3]
  rw [fderiv_Xarr_apply P mn z a 0, fderiv_Xarr_apply P mn z a 1, fderiv_Xarr_apply P mn z a 2]

lemma aB_apply_eq (P : Params) (mn : ℤ × ℤ) (w : E6) (x : E6) :
    aB P mn (toE6.symm w) x =
      aInt P (ev3 1) (Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm w)) * (P.L2 * x 3) +
        (-(aInt P (ev3 0) (Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm w)))) * (P.L3 * x 4) := by
  simp only [aB, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, dH_Xc0, dH_Xc1]
  rfl

/-- **(S2a)** `d𝖺_b = ⋆_X dH^ch` off the axis. -/
theorem extDeriv_aB_aux (P : Params) (h23 : P.L2 = P.L3) (mn : ℤ × ℤ) (y : H) (h : baseUnit P y ≠ latPt mn) :
    extDeriv (fun w : E6 => al1 (aB P mn (toE6.symm w))) (toE6 y) =
      starXdhCh P mn y := by
  obtain ⟨z, rfl⟩ := toE6.symm.surjective y
  rw [Equiv.apply_symm_apply] at *
  have hz := axis_ne P h23 mn (toE6.symm z) h
  have hL : DifferentiableAt ℝ (fun w : E6 => aB P mn (toE6.symm w)) z :=
    (contDiffAt_aB P h23 mn h).differentiableAt (by simp)
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv]
  have hE : extDeriv (fun w : E6 => al1 (aB P mn (toE6.symm w))) z ![v 0, v 1] =
      fderiv ℝ (fun w => aB P mn (toE6.symm w) (v 1)) z (v 0) - fderiv ℝ (fun w => aB P mn (toE6.symm w) (v 0)) z (v 1) :=
    D4.extDeriv_oneForm_at (fun w => aB P mn (toE6.symm w)) hL (v 0) (v 1)
  rw [hE]
  have hdA : ∀ v : E3a, DifferentiableAt ℝ
      (fun w : E6 => aInt P v (Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm w))) z := fun v =>
    (HasFDerivAt.comp (g := aInt P v) (f := fun w : E6 => Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm w)) z
      (differentiableAt_aInt P v hz).hasFDerivAt (hX_diff P mn z).hasFDerivAt).differentiableAt
  have hder : ∀ x a : E6, fderiv ℝ (fun w => aB P mn (toE6.symm w) x) z a =
      fderiv ℝ (fun w : E6 => aInt P (ev3 1) (Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm w))) z a * (P.L2 * x 3) +
        (-fderiv ℝ (fun w : E6 => aInt P (ev3 0) (Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm w))) z a) * (P.L3 * x 4) := by
    intro x a
    have hfun : (fun w => aB P mn (toE6.symm w) x) = fun w =>
        aInt P (ev3 1) (Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm w)) * (P.L2 * x 3) +
        (-(aInt P (ev3 0) (Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm w)))) * (P.L3 * x 4) :=
      funext fun w => aB_apply_eq P mn w x
    have hh := ((hdA (ev3 1)).hasFDerivAt.mul_const (P.L2 * x 3)).add
        (((hdA (ev3 0)).hasFDerivAt.neg).mul_const (P.L3 * x 4))
    rw [hfun]
    have e := congrArg (fun L => L a) hh.fderiv
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply,
      smul_eq_mul] at e
    refine e.trans ?_
    ring
  have hdiv := fderiv_aInt_div P hz
  have h11 := eq_sub_of_add_eq' hdiv
  simp only [hder, fderiv_aInt_X P mn _ z _ hz, fderiv_aInt_z P _ hz, h11]
  simp only [starXdhCh, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, wedge2_apply,
    dH_Xc0, dH_Xc1, dH_Xc2, smul_eq_mul]
  try simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

end CD
end Curv
end Approx
end EinsteinSmallDiameter
