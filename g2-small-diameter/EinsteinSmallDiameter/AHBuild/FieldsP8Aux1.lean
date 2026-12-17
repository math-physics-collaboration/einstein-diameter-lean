import EinsteinSmallDiameter.AHBuild.Frame
import EinsteinSmallDiameter.AHBuild.Equivariance
import EinsteinSmallDiameter.AHBuild.Landen
import EinsteinSmallDiameter.AHBuild.Stereo

/-!
# L7, lemma P8 (`metric_eq`), part 1: the computation on `E4`

For `|z|² = 2K(k)`, `0 < k < 1`:
`gField (paramE4 z) (dparamE4 v) (dparamE4 w) = classicalMetric (E(k)) (1 − k²) z v w`.

Route: `gField y v w = Gform (Sinv y) (dSinv v) (dSinv w)` (bilinearity); `Sinv ∘ paramE4 = PhiZ` on
`{|z|² > π}`, so `dSinv ∘ dparamE4 = dPhiZ = dConjCLM` (G-frame); `Gform` is `O(3)`-equivariant (G-eqv), so
the value is `Gform Λ X_v X_w` with `X = Λ' dt + [σ̂, Λ]`; `Gform_diag` (G-eqv) and the four coefficient
identities of G-landen finish. The final identity is proved once with abstract real atoms
(`Gform_profile`).
-/

open scoped ContDiff Topology
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Construction.AHEndModel
  EinsteinSmallDiameter.AHClassical

namespace EinsteinSmallDiameter.AHBuild.FieldsP8Aux1

/-! ### Entries of `X = dt Λ' + [σ̂, Λ]` at diagonal `Λ` -/

section Entries

variable (dt p q r s1 s2 s3 a b c : ℝ)

/-- Shorthand for `dt • diag(p,q,r) + [[s]ₓ, diag(a,b,c)]`. -/
def Xm : M3 :=
  dt • mdiag p q r + (mmul (skewM s1 s2 s3) (mdiag a b c) - mmul (mdiag a b c) (skewM s1 s2 s3))

theorem Xm_eq : dt • mdiag p q r + (mmul (skewM s1 s2 s3) (mdiag a b c) - mmul (mdiag a b c) (skewM s1 s2 s3))
    = Xm dt p q r s1 s2 s3 a b c := rfl

theorem Xm_00 : Xm dt p q r s1 s2 s3 a b c 0 0 = dt * p := by
  simp [Xm, mmul, mdiag, skewM]
theorem Xm_11 : Xm dt p q r s1 s2 s3 a b c 1 1 = dt * q := by
  simp [Xm, mmul, mdiag, skewM]
theorem Xm_22 : Xm dt p q r s1 s2 s3 a b c 2 2 = dt * r := by
  simp [Xm, mmul, mdiag, skewM]
theorem Xm_01 : Xm dt p q r s1 s2 s3 a b c 0 1 = s3 * (a - b) := by
  simp [Xm, mmul, mdiag, skewM]; ring
theorem Xm_10 : Xm dt p q r s1 s2 s3 a b c 1 0 = s3 * (a - b) := by
  simp [Xm, mmul, mdiag, skewM]; ring
theorem Xm_02 : Xm dt p q r s1 s2 s3 a b c 0 2 = s2 * (c - a) := by
  simp [Xm, mmul, mdiag, skewM]; ring
theorem Xm_20 : Xm dt p q r s1 s2 s3 a b c 2 0 = s2 * (c - a) := by
  simp [Xm, mmul, mdiag, skewM]; ring
theorem Xm_12 : Xm dt p q r s1 s2 s3 a b c 1 2 = s1 * (b - c) := by
  simp [Xm, mmul, mdiag, skewM]; ring
theorem Xm_21 : Xm dt p q r s1 s2 s3 a b c 2 1 = s1 * (b - c) := by
  simp [Xm, mmul, mdiag, skewM]; ring

end Entries

/-- **The scalar identity** (abstract real atoms): `Gform_diag` evaluated on the entries of `Xm`, with
`b = −a/2 + n`, `c = −a/2 − n`, `q = −p/2 + e`, `r = −p/2 − e`. -/
theorem scalar_identity (cN c8 c3 c6 n a p e dt dt' s1 s2 s3 s1' s2' s3' : ℝ) :
    let b := -a / 2 + n
    let c := -a / 2 - n
    let q := -p / 2 + e
    let r := -p / 2 - e
    cN * (dt * q * (dt' * q) + s1 * (b - c) * (s1' * (b - c)) + s1 * (b - c) * (s1' * (b - c)) +
        dt * r * (dt' * r) - dt * p * (dt' * p) / 2) +
      c8 * (n ^ 2 * ((dt * q - dt * r) * (dt' * q - dt' * r))) +
      c3 * (s3 * (a - b) * (s3' * (a - b)) + s2 * (c - a) * (s2' * (c - a))) +
      c6 * (n * ((s3 * (a - b) * (s3' * (a - b)) - s2 * (c - a) * (s2' * (c - a)) +
        s3' * (a - b) * (s3 * (a - b)) - s2' * (c - a) * (s2 * (c - a))) / 2)) =
    (cN / 2 + c8 * n ^ 2) * (2 * e) ^ 2 * (dt * dt') + 2 * cN * (2 * n) ^ 2 * (s1 * s1') +
      (c3 - n * c6) * (a - c) ^ 2 * (s2 * s2') + (c3 + n * c6) * (a - b) ^ 2 * (s3 * s3') := by
  intro b c q r
  simp only [b, c, q, r]
  ring

/-- `LamK1` is the diagonal matrix of its eigenvalues. -/
theorem LamK1_eq (k1 : ℝ) :
    LamK1 k1 = mdiag (lamTop (k1 ^ 2)) (-lamTop (k1 ^ 2) / 2 + alphaC * k1)
      (-lamTop (k1 ^ 2) / 2 - alphaC * k1) := by
  unfold LamK1; rfl

/-- **`Gform` at the profile on the vectors `dt Λ' + [σ̂, Λ]`**, for a derivative profile of the form
`Λ' = diag(p, −p/2 + e, −p/2 − e)`. -/
theorem Gform_profile {k1 : ℝ} (hk : k1 ^ 2 < 1) (p e dt dt' s1 s2 s3 s1' s2' s3' : ℝ) :
    Gform (LamK1 k1)
        (dt • mdiag p (-p / 2 + e) (-p / 2 - e) +
          (mmul (skewM s1 s2 s3) (LamK1 k1) - mmul (LamK1 k1) (skewM s1 s2 s3)))
        (dt' • mdiag p (-p / 2 + e) (-p / 2 - e) +
          (mmul (skewM s1' s2' s3') (LamK1 k1) - mmul (LamK1 k1) (skewM s1' s2' s3'))) =
      (cNu (k1 ^ 2) / 2 + c8 (k1 ^ 2) * (alphaC * k1) ^ 2) * (2 * e) ^ 2 * (dt * dt') +
        2 * cNu (k1 ^ 2) * (2 * (alphaC * k1)) ^ 2 * (s1 * s1') +
        (c3 (k1 ^ 2) - alphaC * k1 * c6 (k1 ^ 2)) *
          (lamTop (k1 ^ 2) - (-lamTop (k1 ^ 2) / 2 - alphaC * k1)) ^ 2 * (s2 * s2') +
        (c3 (k1 ^ 2) + alphaC * k1 * c6 (k1 ^ 2)) *
          (lamTop (k1 ^ 2) - (-lamTop (k1 ^ 2) / 2 + alphaC * k1)) ^ 2 * (s3 * s3') := by
  rw [Gform_diag hk, LamK1_eq k1]
  simp only [Xm_eq, Xm_00, Xm_11, Xm_22, Xm_01, Xm_10, Xm_02, Xm_20, Xm_12, Xm_21]
  have h := scalar_identity (cNu (k1 ^ 2)) (c8 (k1 ^ 2)) (c3 (k1 ^ 2)) (c6 (k1 ^ 2)) (alphaC * k1)
    (lamTop (k1 ^ 2)) p e dt dt' s1 s2 s3 s1' s2' s3'
  simp only at h
  rw [h]

/-! ### `PhiZ` lies on `S⁴ ∖ {pole}`, and `Sinv ∘ paramE4 = PhiZ` -/

theorem ne_zero_of_pi_lt {z : C2} (hz : Real.pi < sqNorm z) : z ≠ 0 := by
  rintro rfl
  have : sqNorm (0 : C2) = 0 := by simp [sqNorm]
  rw [this] at hz
  linarith [Real.pi_pos]

theorem isOrth_RzM {z : C2} (hz : z ≠ 0) : IsOrth (RzM z) :=
  ⟨RzM_transpose_mul hz, RzM_mul_transpose hz⟩

theorem k1_sq_lt {z : C2} (hz : Real.pi < sqNorm z) : k1OfT (sqNorm z) ^ 2 < 1 := by
  obtain ⟨h0, h1⟩ := k1OfT_mem hz
  nlinarith

theorem onS4_PhiZ {z : C2} (hz : Real.pi < sqNorm z) : OnS4 (PhiZ z) := by
  have h0 : 0 < sqNorm z := lt_trans Real.pi_pos hz
  have hk := k1_sq_lt hz
  have e : PhiZ z = mmul (mmul (ofSO3 ⟨Rz z, ModelDaAux1.Rz_mem' h0⟩) (LamK1 (k1OfT (sqNorm z))))
      (mT (ofSO3 ⟨Rz z, ModelDaAux1.Rz_mem' h0⟩)) := by
    unfold PhiZ; rfl
  rw [e]
  exact onS4_conj _ (onS4_LamK1 (by linarith))

/-- `x > 1/√6 ⇒ x³ − x/2 > −1/(3√6)`. -/
theorem cubic_gt {x : ℝ} (hx : 1 / Real.sqrt 6 < x) : -1 / (3 * Real.sqrt 6) < x ^ 3 - x / 2 := by
  have hs0 : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hs : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  set s := Real.sqrt 6
  have hu : 1 < x * s := by
    rw [div_lt_iff₀ hs0] at hx; linarith
  have key : (x ^ 3 - x / 2 + 1 / (3 * s)) * (6 * s) = (x * s - 1) ^ 2 * (x * s + 2) := by
    have h3 : s ^ 3 = 6 * s := by rw [pow_succ, hs]
    have hinv : s * s⁻¹ = 1 := mul_inv_cancel₀ hs0.ne'
    linear_combination (-x ^ 3) * h3 + 2 * hinv
  have hpos : 0 < (x * s - 1) ^ 2 * (x * s + 2) := by
    have : 0 < (x * s - 1) ^ 2 := by nlinarith
    nlinarith
  have h6 : 0 < 6 * s := by linarith
  have : 0 < x ^ 3 - x / 2 + 1 / (3 * s) := by
    rw [← key] at hpos
    exact pos_of_mul_pos_left hpos h6.le
  have e : -1 / (3 * s) = -(1 / (3 * s)) := by ring
  linarith

theorem mdet_PhiZ_ne {z : C2} (hz : Real.pi < sqNorm z) :
    mdet (PhiZ z) ≠ -1 / (3 * Real.sqrt 6) := by
  have e : PhiZ z = cjg (RzM z) (LamK1 (k1OfT (sqNorm z))) := by unfold PhiZ cjg; rfl
  rw [e, mdet_cjg (isOrth_RzM (ne_zero_of_pi_lt hz)), mdet_LamK1]
  exact (ne_of_lt (cubic_gt (lamTop_gt (k1_sq_lt hz)))).symm

theorem Sinv_paramE4 {z : C2} (hz : Real.pi < sqNorm z) : Sinv (paramE4 z) = PhiZ z := by
  unfold paramE4
  exact Sinv_stereo_of_mdet_ne (onS4_PhiZ hz) (mdet_PhiZ_ne hz)

theorem PhiZ_fun : PhiZ = fun z' => mmul (mmul (RzM z') (LamK1 (k1OfT (sqNorm z')))) (mT (RzM z')) := by
  funext z'; unfold PhiZ; rfl

theorem contDiffAt_PhiZ {z : C2} (hz : Real.pi < sqNorm z) : ContDiffAt ℝ ∞ PhiZ z := by
  rw [PhiZ_fun]
  exact contDiffAt_conjProfile (ne_zero_of_pi_lt hz) (fun s => LamK1 (k1OfT s))
    (contDiffAt_LamK1_k1OfT hz)

theorem contDiffAt_paramE4 {z : C2} (hz : Real.pi < sqNorm z) : ContDiffAt ℝ ∞ paramE4 z := by
  have e : paramE4 = stereo ∘ PhiZ := by funext z'; unfold paramE4; rfl
  rw [e]
  exact (contDiffAt_stereo (ne_of_lt (mtr_pole_lt_of_mdet_ne (onS4_PhiZ hz) (mdet_PhiZ_ne hz)))).comp z
    (contDiffAt_PhiZ hz)

theorem isOpen_pi_lt : IsOpen {z' : C2 | Real.pi < sqNorm z'} :=
  isOpen_lt continuous_const ModelDbAux4.cd_sqNorm.continuous

/-- `dSinv ∘ dparamE4 = dPhiZ`. -/
theorem dSinv_comp_dparamE4 {z : C2} (hz : Real.pi < sqNorm z) (L' : M3)
    (hL : HasDerivAt (fun t => LamK1 (k1OfT t)) L' (sqNorm z)) :
    (fderiv ℝ Sinv (paramE4 z)).comp (fderiv ℝ paramE4 z) =
      dConjCLM z (LamK1 (k1OfT (sqNorm z))) L' := by
  have hP : HasFDerivAt paramE4 (fderiv ℝ paramE4 z) z :=
    ((contDiffAt_paramE4 hz).differentiableAt (by simp)).hasFDerivAt
  have hS : HasFDerivAt Sinv (fderiv ℝ Sinv (paramE4 z)) (paramE4 z) :=
    ((contDiff_Sinv.differentiable (by simp)) _).hasFDerivAt
  have h1 := hS.comp z hP
  have hev : (Sinv ∘ paramE4) =ᶠ[𝓝 z] PhiZ := by
    filter_upwards [isOpen_pi_lt.mem_nhds hz] with z' hz'
    exact Sinv_paramE4 hz'
  exact h1.unique ((hasFDerivAt_PhiZ hz L' hL).congr_of_eventuallyEq hev)

/-! ### `gField` as the pullback of `Gform` -/

/-- `Gform S` as a bilinear map. -/
noncomputable def GformL (S : M3) : M3 →ₗ[ℝ] M3 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (Gform S) (fun X X' Y => Gform_add_left S X X' Y)
    (fun c X Y => Gform_smul_left S c X Y) (fun X Y Y' => Gform_add_right S X Y Y')
    (fun c X Y => Gform_smul_right S c X Y)

theorem GformL_apply (S X Y : M3) : GformL S X Y = Gform S X Y := rfl

theorem E4_decomp (v : E4) : v = ∑ a, ycoord a v • basisE4 a := by
  have h := (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr (v : EuclideanSpace ℝ (Fin 4))
  simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at h
  exact h.symm

/-- `gField y v w = G(Sinv y)(dSinv v, dSinv w)`. -/
theorem gField_apply_eq (y v w : E4) :
    gField y v w = Gform (Sinv y) (fderiv ℝ Sinv y v) (fderiv ℝ Sinv y w) := by
  conv_rhs => rw [E4_decomp v, E4_decomp w]
  rw [← GformL_apply]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, GformL_apply]
  unfold gField gmat
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  ring

/-! ### Assembly on `E4` -/

/-- **P8 on `E4`.** -/
theorem gField_paramE4_eq (k : ℝ) (hk0 : 0 < k) (hk1 : k < 1) (z : C2) (hz : sqNorm z = 2 * ellipticK k)
    (v w : C2) :
    gField (paramE4 z) (fderiv ℝ paramE4 z v) (fderiv ℝ paramE4 z w) =
      classicalMetric (ellipticE k) (1 - k ^ 2) z v w := by
  have ht : Real.pi < sqNorm z := hz ▸ pi_lt_two_mul_ellipticK hk0 hk1
  have hL := hasDerivAt_LamK1_k1OfT ht
  have hD := dSinv_comp_dparamE4 ht _ hL
  have hv : ∀ u : C2, fderiv ℝ Sinv (paramE4 z) (fderiv ℝ paramE4 z u) =
      ((fderiv ℝ Sinv (paramE4 z)).comp (fderiv ℝ paramE4 z)) u := fun u => rfl
  rw [gField_apply_eq, Sinv_paramE4 ht, hv, hv, hD, dConjCLM_apply, dConjCLM_apply]
  have hcj := Gform_cjg (isOrth_RzM (ne_zero_of_pi_lt ht))
  unfold cjg at hcj
  unfold PhiZ
  rw [hcj]
  unfold sigmaSkew
  rw [Gform_profile (k1_sq_lt ht)]
  simp only [classicalMetric]
  rw [metric_coeff_dt hk0 hk1 hz.symm, metric_coeff_sigma1 hk0 hk1 hz.symm,
    metric_coeff_sigma2 hk0 hk1 hz.symm, metric_coeff_sigma3 hk0 hk1 hz.symm]

end EinsteinSmallDiameter.AHBuild.FieldsP8Aux1
