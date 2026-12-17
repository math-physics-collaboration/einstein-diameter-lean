import EinsteinSmallDiameter.AHBuild.Metric
import EinsteinSmallDiameter.AHBuild.Frame
import EinsteinSmallDiameter.AHBuild.Landen
import EinsteinSmallDiameter.AHBuild.Stereo
import EinsteinSmallDiameter.AHBuild.Equivariance
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# L7, lemmas P1 and P2: the parametrization is smooth and a local diffeomorphism on `{|z|² > π}`

The statements are made for any `f : C2 → AHY` whose underlying point is `paramE4 z` on
`{|z|² > π}` (hypothesis `hf`), because `paramY` is defined in `Fields.lean`, which this file must not
import. Wiring in `Fields.lean`:

* P1: `exact FieldsP1Aux1.contMDiffOn_of paramY (fun w hw => congrArg toE4 (dif_pos hw : paramY w = _))`;
* P2: `exact FieldsP1Aux1.isLocalDiffeomorphOn_of paramY (fun w hw => congrArg toE4 (dif_pos hw : paramY w = _))`.

Route of P2 (no use of P8): `Sinv ∘ paramE4 = PhiZ` near `z` (G-stereo), so `dSinv ∘ dparamE4 = dPhiZ`
(G-frame, G-landen); `dPhiZ w = R(dt(w) Λ' + [σ̂(w), Λ])Rᵀ` vanishes only for `w = 0`: the diagonal gives
`dt(w)(λ₂' − λ₃') = 0` with `λ₂' − λ₃' = 2α dk₁/dt > 0`, the off-diagonal entries give `σ_l(w)(λ_i − λ_j) = 0`
with distinct `λ_i`, and `(dt, σ₁, σ₂, σ₃)` is a coframe. Then the injective form of the inverse function
theorem (`TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv`).
-/

open scoped ContDiff Manifold Topology ComplexConjugate
open Bundle EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Construction.AHEndModel
  EinsteinSmallDiameter.AHClassical TopologicalSpace

namespace EinsteinSmallDiameter.AHBuild.FieldsP1Aux1

/-! ### The open set -/

/-- The set `{|z|² > π}` is open. -/
theorem isOpen_U : IsOpen {z : C2 | Real.pi < sqNorm z} :=
  isOpen_lt continuous_const ModelDbAux4.cd_sqNorm.continuous

theorem sqNorm_pos {z : C2} (hz : Real.pi < sqNorm z) : 0 < sqNorm z :=
  lt_trans Real.pi_pos hz

theorem ne_zero_of {z : C2} (hz : Real.pi < sqNorm z) : z ≠ 0 := by
  rintro rfl
  have : sqNorm (0 : C2) = 0 := by simp [sqNorm]
  rw [this] at hz
  exact absurd hz (not_lt.mpr Real.pi_pos.le)

/-! ### `PhiZ z` lies on `S⁴ ∩ Y` -/

/-- `x³ − x/2 > −1/(3√6)` for `x > 1/√6`. -/
theorem b0_lt_cube {l : ℝ} (hl : 1 / Real.sqrt 6 < l) : -1 / (3 * Real.sqrt 6) < l ^ 3 - l / 2 := by
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h6p : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  set s := 1 / Real.sqrt 6 with hs_def
  have hsp : 0 < s := by positivity
  have hs2 : s ^ 2 = 1 / 6 := by rw [hs_def, div_pow, h6]; norm_num
  have hb : -1 / (3 * Real.sqrt 6) = s ^ 3 - s / 2 := by
    have : s ^ 3 = s * s ^ 2 := by ring
    rw [this, hs2, hs_def]
    ring
  rw [hb]
  have hd : 0 < l - s := by linarith
  have hfac : l ^ 3 - l / 2 - (s ^ 3 - s / 2) = (l - s) * (l ^ 2 + l * s + s ^ 2 - 1 / 2) := by ring
  have hls : s * s < l * s := mul_lt_mul_of_pos_right hl hsp
  have hll : s * s < l * l := mul_self_lt_mul_self hsp.le hl
  have h2 : 0 < l ^ 2 + l * s + s ^ 2 - 1 / 2 := by nlinarith
  have := mul_pos hd h2
  linarith

/-- `R(z)` as an element of `SO(3)` (`z ≠ 0`). -/
noncomputable def rotOf (z : C2) (hz : 0 < sqNorm z) : SO3 := ⟨Rz z, ModelDaAux1.Rz_mem' hz⟩

theorem ofSO3_rotOf (z : C2) (hz : 0 < sqNorm z) : ofSO3 (rotOf z hz) = RzM z := rfl

theorem PhiZ_eq (z : C2) :
    PhiZ z = mmul (mmul (RzM z) (LamK1 (k1OfT (sqNorm z)))) (mT (RzM z)) := by
  rw [PhiZ]

theorem k1_sq_lt {z : C2} (hz : Real.pi < sqNorm z) : k1OfT (sqNorm z) ^ 2 < 1 := by
  obtain ⟨h0, h1⟩ := k1OfT_mem hz
  nlinarith

theorem PhiZ_onS4 {z : C2} (hz : Real.pi < sqNorm z) : OnS4 (PhiZ z) := by
  rw [PhiZ_eq, ← ofSO3_rotOf z (sqNorm_pos hz)]
  exact onS4_conj _ (onS4_LamK1 (by linarith [k1_sq_lt hz]))

theorem PhiZ_mdet_gt {z : C2} (hz : Real.pi < sqNorm z) :
    -1 / (3 * Real.sqrt 6) < mdet (PhiZ z) := by
  have h := mdet_cjg (isOrth_ofSO3 (rotOf z (sqNorm_pos hz))) (LamK1 (k1OfT (sqNorm z)))
  unfold cjg at h
  rw [ofSO3_rotOf] at h
  rw [PhiZ_eq, h, mdet_LamK1]
  exact b0_lt_cube (lamTop_gt (k1_sq_lt hz))

theorem mtr_PhiZ_pole_ne {z : C2} (hz : Real.pi < sqNorm z) : mtr (mmul (PhiZ z) pole) ≠ 1 :=
  (mtr_pole_lt_of_mdet_ne (PhiZ_onS4 hz) (PhiZ_mdet_gt hz).ne').ne

theorem Sinv_paramE4 {z : C2} (hz : Real.pi < sqNorm z) : Sinv (paramE4 z) = PhiZ z := by
  rw [paramE4]
  exact Sinv_stereo_of_mdet_ne (PhiZ_onS4 hz) (PhiZ_mdet_gt hz).ne'

/-! ### Smoothness (P1) -/

theorem contDiffAt_PhiZ {z : C2} (hz : Real.pi < sqNorm z) : ContDiffAt ℝ ∞ PhiZ z := by
  have h := contDiffAt_conjProfile (ne_zero_of hz) (fun s => LamK1 (k1OfT s))
    (contDiffAt_LamK1_k1OfT hz)
  have he : PhiZ = fun z' => mmul (mmul (RzM z') ((fun s => LamK1 (k1OfT s)) (sqNorm z')))
      (mT (RzM z')) := by
    funext z'
    exact PhiZ_eq z'
  rw [he]
  exact h

theorem contDiffAt_paramE4 {z : C2} (hz : Real.pi < sqNorm z) : ContDiffAt ℝ ∞ paramE4 z := by
  have he : paramE4 = stereo ∘ PhiZ := by
    funext z'
    rw [Function.comp_apply, paramE4]
  rw [he]
  exact (contDiffAt_stereo (mtr_PhiZ_pole_ne hz)).comp z (contDiffAt_PhiZ hz)

/-- **P1 (generic form).** A map `f : C2 → AHY` whose underlying point is `paramE4 z` on `{|z|² > π}` is
`C^∞` there. -/
theorem contMDiffOn_of (f : C2 → AHY)
    (hf : ∀ z, Real.pi < sqNorm z → toE4 (f z) = paramE4 z) :
    ContMDiffOn 𝓘(ℝ, C2) 𝓘(ℝ, E4) ∞ f {z | Real.pi < sqNorm z} := by
  intro z hz
  apply ContMDiffAt.contMDiffWithinAt
  have hU : {z' : C2 | Real.pi < sqNorm z'} ∈ 𝓝 z := isOpen_U.mem_nhds hz
  have h1 : ContMDiffAt 𝓘(ℝ, C2) 𝓘(ℝ, E4) ∞ (Subtype.val ∘ (f : C2 → ↥Yset)) z := by
    have h2 : ContMDiffAt 𝓘(ℝ, C2) 𝓘(ℝ, E4) ∞ paramE4 z := (contDiffAt_paramE4 hz).contMDiffAt
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hU] with z' hz'
    exact hf z' hz'
  exact (ContMDiffAt.subtypeVal_comp_iff Yset (f : C2 → ↥Yset) z).mp h1

/-! ### Injectivity of the differential (P2) -/

/-- `(dt, σ₁, σ₂, σ₃)` is a coframe at `z ≠ 0`. -/
theorem coframe_inj {z w : C2} (hz : sqNorm z ≠ 0) (h0 : dtF z w = 0) (h1 : sigma1 z w = 0)
    (h2 : sigma2 z w = 0) (h3 : sigma3 z w = 0) : w = 0 := by
  unfold dtF at h0
  unfold sigma1 at h1
  unfold sigma2 at h2
  unfold sigma3 at h3
  rw [div_eq_zero_iff] at h1 h2 h3
  have hA : z.1 * w.2 - z.2 * w.1 = 0 := by
    apply Complex.ext
    · rcases h2 with h | h
      · simp only [Complex.zero_re]; linarith
      · exact absurd h hz
    · rcases h1 with h | h
      · simp only [Complex.zero_im]; linarith
      · exact absurd h hz
  have hB : conj z.1 * w.1 + conj z.2 * w.2 = 0 := by
    apply Complex.ext
    · simp only [Complex.zero_re]; linarith
    · rcases h3 with h | h
      · simp only [Complex.zero_im]; linarith
      · exact absurd h hz
  have hS : z.1 * conj z.1 + z.2 * conj z.2 = ((sqNorm z : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.mul_conj, sqNorm]
    push_cast
    ring
  have hSne : ((sqNorm z : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hz
  have e1 : w.1 * ((sqNorm z : ℝ) : ℂ) =
      z.1 * (conj z.1 * w.1 + conj z.2 * w.2) - conj z.2 * (z.1 * w.2 - z.2 * w.1) := by
    rw [← hS]; ring
  have e2 : w.2 * ((sqNorm z : ℝ) : ℂ) =
      z.2 * (conj z.1 * w.1 + conj z.2 * w.2) + conj z.1 * (z.1 * w.2 - z.2 * w.1) := by
    rw [← hS]; ring
  rw [hA, hB] at e1 e2
  simp only [mul_zero, sub_zero, add_zero] at e1 e2
  have hw1 : w.1 = 0 := (mul_eq_zero.mp e1).resolve_right hSne
  have hw2 : w.2 = 0 := (mul_eq_zero.mp e2).resolve_right hSne
  exact Prod.ext hw1 hw2

/-- If `R` is orthogonal and `R X Rᵀ = 0` then `X = 0`. -/
theorem conj_eq_zero {R X : M3} (hR : mmul (mT R) R = mId) (h : mmul (mmul R X) (mT R) = 0) :
    X = 0 := by
  apply toMat_injective
  have h' := congrArg toMat h
  have hR' := congrArg toMat hR
  simp only [toMat_mmul, toMat_mT] at h' hR'
  have hId : toMat mId = 1 := by
    ext i j; simp [toMat, mId, Matrix.one_apply]
  have h0 : toMat (0 : M3) = 0 := by
    ext i j; simp [toMat]
  rw [hId] at hR'
  rw [h0] at h' ⊢
  calc toMat X = ((toMat R).transpose * toMat R) * toMat X * ((toMat R).transpose * toMat R) := by
        rw [hR']; simp
    _ = (toMat R).transpose * (toMat R * toMat X * (toMat R).transpose) * toMat R := by
        simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h']; simp

/-- Entries of `dt Λ' + [σ̂, Λ]` at diagonal `Λ`, `Λ'`. -/
theorem diag_skew_eq_zero {dt p0 p1 p2 l0 l1 l2 a b c : ℝ}
    (hX : dt • mdiag p0 p1 p2 + (mmul (skewM a b c) (mdiag l0 l1 l2) -
      mmul (mdiag l0 l1 l2) (skewM a b c)) = 0)
    (hp : p1 ≠ p2) (h01 : l0 ≠ l1) (h02 : l0 ≠ l2) (h12 : l1 ≠ l2) :
    dt = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0 := by
  have e : ∀ i j, (dt • mdiag p0 p1 p2 + (mmul (skewM a b c) (mdiag l0 l1 l2) -
      mmul (mdiag l0 l1 l2) (skewM a b c))) i j = 0 := fun i j => by rw [hX]; rfl
  have e11 := e 1 1
  have e22 := e 2 2
  have e01 := e 0 1
  have e02 := e 0 2
  have e12 := e 1 2
  simp [mmul, mdiag, skewM] at e11 e22 e01 e02 e12
  have hdt : dt = 0 := by
    rcases e11 with h | h
    · exact h
    rcases e22 with h' | h'
    · exact h'
    exact absurd (h.trans h'.symm) hp
  have hc : c * (l0 - l1) = 0 := by rw [← e01]; ring
  have hb : b * (l2 - l0) = 0 := by rw [← e02]; ring
  have ha : a * (l1 - l2) = 0 := by rw [← e12]; ring
  exact ⟨hdt, (mul_eq_zero.mp ha).resolve_right (sub_ne_zero.mpr h12),
    (mul_eq_zero.mp hb).resolve_right (sub_ne_zero.mpr (Ne.symm h02)),
    (mul_eq_zero.mp hc).resolve_right (sub_ne_zero.mpr h01)⟩

/-- The profile data at `t > π` are nondegenerate: `λ₁ ≠ λ₂`, `λ₁ ≠ λ₃`, `λ₂ ≠ λ₃`, `λ₂' ≠ λ₃'`. -/
theorem profile_nondeg {t : ℝ} (ht : Real.pi < t) :
    let k := k1OfT t
    let l := lamTop (k ^ 2)
    let d := (1 - k) / (2 * (Kmu (k ^ 2) - k * Dmu (k ^ 2)))
    let L0 := -(k * d) / (2 * l)
    (-L0 / 2 + alphaC * d ≠ -L0 / 2 - alphaC * d) ∧ l ≠ -l / 2 + alphaC * k ∧
      l ≠ -l / 2 - alphaC * k ∧ -l / 2 + alphaC * k ≠ -l / 2 - alphaC * k := by
  intro k l d L0
  obtain ⟨hk0, hk1⟩ := k1OfT_mem ht
  have hα : 0 < alphaC := Real.sqrt_pos.mpr (by norm_num)
  have hα2 : alphaC ^ 2 = 3 / 8 := Real.sq_sqrt (by norm_num)
  have hl0 : 0 ≤ l := Real.sqrt_nonneg _
  have hl2 : l ^ 2 = 2 / 3 - k ^ 2 / 2 := lamTop_sq (by nlinarith)
  have hKD : 0 < Kmu (k ^ 2) - k * Dmu (k ^ 2) := landen_K_sub_kD_pos (by linarith) hk1
  have hd : 0 < d := div_pos (by linarith) (by linarith)
  have hαl : alphaC < 3 / 2 * l := by nlinarith
  have hαk : alphaC * k < alphaC := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; nlinarith
  · intro h; nlinarith
  · intro h; nlinarith
  · intro h; nlinarith

/-- **`dPhiZ` is injective** at `|z|² > π`. -/
theorem dPhiZ_eq_zero {z w : C2} (hz : Real.pi < sqNorm z) (L' : M3)
    (hL : HasDerivAt (fun t => LamK1 (k1OfT t)) L' (sqNorm z))
    (h : dConjCLM z (LamK1 (k1OfT (sqNorm z))) L' w = 0) : w = 0 := by
  have hL' := hL.unique (hasDerivAt_LamK1_k1OfT hz)
  subst hL'
  rw [dConjCLM_apply] at h
  have hX := conj_eq_zero (RzM_transpose_mul (ne_zero_of hz)) h
  obtain ⟨hp, h01, h02, h12⟩ := profile_nondeg hz
  rw [LamK1] at hX
  obtain ⟨h0, h1, h2, h3⟩ := diag_skew_eq_zero hX hp h01 h02 h12
  exact coframe_inj (sqNorm_pos hz).ne' h0 h1 h2 h3

/-- `d(paramE4)` is injective at `|z|² > π` (since `Sinv ∘ paramE4 = PhiZ` near `z`). -/
theorem fderiv_paramE4_injective {z : C2} (hz : Real.pi < sqNorm z) :
    Function.Injective (fderiv ℝ paramE4 z) := by
  have hU : {z' : C2 | Real.pi < sqNorm z'} ∈ 𝓝 z := isOpen_U.mem_nhds hz
  have heq : (Sinv ∘ paramE4) =ᶠ[𝓝 z] PhiZ := by
    filter_upwards [hU] with z' hz'
    exact Sinv_paramE4 hz'
  have hd1 : HasFDerivAt (Sinv ∘ paramE4) ((fderiv ℝ Sinv (paramE4 z)).comp (fderiv ℝ paramE4 z)) z :=
    ((contDiff_Sinv.differentiable (by simp) _).hasFDerivAt).comp z
      ((contDiffAt_paramE4 hz).differentiableAt (by simp)).hasFDerivAt
  have hd2 := (hasFDerivAt_PhiZ hz _ (hasDerivAt_LamK1_k1OfT hz)).congr_of_eventuallyEq heq
  have huniq := hd1.unique hd2
  rw [injective_iff_map_eq_zero]
  intro w hw
  refine dPhiZ_eq_zero hz _ (hasDerivAt_LamK1_k1OfT hz) ?_
  rw [← huniq, ContinuousLinearMap.comp_apply, hw, map_zero]

/-- The differential of `f` (as in P1) is injective at `|z|² > π`. -/
theorem mfderiv_injective_of (f : C2 → AHY)
    (hf : ∀ z, Real.pi < sqNorm z → toE4 (f z) = paramE4 z) {z : C2} (hz : Real.pi < sqNorm z) :
    Function.Injective (mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) f z) := by
  have hU : {z' : C2 | Real.pi < sqNorm z'} ∈ 𝓝 z := isOpen_U.mem_nhds hz
  have hfd : MDifferentiableAt 𝓘(ℝ, C2) 𝓘(ℝ, E4) (f : C2 → ↥Yset) z :=
    ((contMDiffOn_of f hf z hz).contMDiffAt hU).mdifferentiableAt (by simp)
  have hval : MDifferentiableAt 𝓘(ℝ, E4) 𝓘(ℝ, E4) (Subtype.val : ↥Yset → E4) (f z) :=
    (contMDiff_subtypeVal (n := ∞) (f z)).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp z hval hfd
  have heq : (Subtype.val ∘ (f : C2 → ↥Yset)) =ᶠ[𝓝 z] paramE4 := by
    filter_upwards [hU] with z' hz'
    exact hf z' hz'
  have h2 : mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) (Subtype.val ∘ (f : C2 → ↥Yset)) z = fderiv ℝ paramE4 z := by
    rw [heq.mfderiv_eq, mfderiv_eq_fderiv]
    rfl
  have key : ∀ v, fderiv ℝ paramE4 z v =
      mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (Subtype.val : ↥Yset → E4) (f z)
        (mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) (f : C2 → ↥Yset) z v) := by
    intro v
    rw [← h2, hcomp]
    rfl
  intro v w hvw
  apply fderiv_paramE4_injective hz
  exact (key v).trans ((congrArg _ hvw).trans (key w).symm)

/-- `finrank ℝ C2 = finrank ℝ E4` (`= 4`). -/
theorem finrank_C2_E4 : Module.finrank ℝ C2 = Module.finrank ℝ E4 := by
  rw [Module.finrank_prod, Complex.finrank_real_complex]
  exact (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm

/-- **P2 (generic form).** A map `f : C2 → AHY` whose underlying point is `paramE4 z` on `{|z|² > π}` is a
local diffeomorphism there. -/
theorem isLocalDiffeomorphOn_of (f : C2 → AHY)
    (hf : ∀ z, Real.pi < sqNorm z → toE4 (f z) = paramE4 z) :
    IsLocalDiffeomorphOn 𝓘(ℝ, C2) 𝓘(ℝ, E4) ∞ f {z | Real.pi < sqNorm z} := by
  rintro ⟨z, hz⟩
  exact TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv (contMDiffOn_of f hf) isOpen_U hz
    BoundarylessManifold.isInteriorPoint (by simp) (mfderiv_injective_of f hf hz) finrank_C2_E4

end EinsteinSmallDiameter.AHBuild.FieldsP1Aux1
