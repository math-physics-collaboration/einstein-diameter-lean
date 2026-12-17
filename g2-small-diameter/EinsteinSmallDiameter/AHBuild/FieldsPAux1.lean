import EinsteinSmallDiameter.AHBuild.Metric
import EinsteinSmallDiameter.AHBuild.Stereo
import EinsteinSmallDiameter.AHBuild.Equivariance
import EinsteinSmallDiameter.AHBuild.Landen
import EinsteinSmallDiameter.AHBuild.Frame
import EinsteinSmallDiameter.AHClassical.ModelLeaves
import EinsteinSmallDiameter.AHClassical.ModelD7Aux1

/-!
# Fields, lemmas P6 and P3: helper lemmas about `PhiZ` and `paramE4`

Everything is stated for the underlying functions `PhiZ`, `paramE4`, `rotE4` (the definitions `paramY`,
`rotY`, `rY` live in `Fields.lean`, which this file must not import).
-/

open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Construction.AHEndModel
  EinsteinSmallDiameter.AHClassical

namespace EinsteinSmallDiameter.AHBuild.FieldsPAux1

/-- `R(z)` as an element of `SO(3)` for `z ≠ 0`. -/
noncomputable def rzSO3 {z : C2} (hz : 0 < sqNorm z) : SO3 :=
  ⟨Rz z, EinsteinSmallDiameter.AHClassical.ModelLeaves.Rz_mem hz⟩

theorem ofSO3_rzSO3 {z : C2} (hz : 0 < sqNorm z) : ofSO3 (rzSO3 hz) = RzM z := rfl

theorem PhiZ_eq_cjg (z : C2) :
    PhiZ z = cjg (RzM z) (LamK1 (k1OfT (sqNorm z))) := by
  unfold PhiZ cjg
  rfl

theorem k1_sq_lt_one {z : C2} (hz : Real.pi < sqNorm z) : k1OfT (sqNorm z) ^ 2 < 1 := by
  obtain ⟨h0, h1⟩ := k1OfT_mem hz
  nlinarith

theorem onS4_PhiZ {z : C2} (hz : Real.pi < sqNorm z) : OnS4 (PhiZ z) := by
  have hz0 : 0 < sqNorm z := lt_trans Real.pi_pos hz
  have h := onS4_conj (rzSO3 hz0) (onS4_LamK1 (k1 := k1OfT (sqNorm z))
    (le_of_lt (lt_trans (k1_sq_lt_one hz) (by norm_num))))
  rw [ofSO3_rzSO3] at h
  rw [PhiZ_eq_cjg]
  exact h

theorem mdet_PhiZ {z : C2} (hz : Real.pi < sqNorm z) :
    mdet (PhiZ z) = lamTop (k1OfT (sqNorm z) ^ 2) ^ 3 - lamTop (k1OfT (sqNorm z) ^ 2) / 2 := by
  have hz0 : 0 < sqNorm z := lt_trans Real.pi_pos hz
  rw [PhiZ_eq_cjg, ← ofSO3_rzSO3 hz0, mdet_cjg (isOrth_ofSO3 _), mdet_LamK1]

/-- `x³ − x/2 > −1/(3√6)` for `x > 1/√6`. -/
theorem cubic_gt {x : ℝ} (hx : 1 / Real.sqrt 6 < x) : -1 / (3 * Real.sqrt 6) < x ^ 3 - x / 2 := by
  have h6 : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hs : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  set s := 1 / Real.sqrt 6 with hsdef
  have hs0 : 0 < s := by positivity
  have hs2 : s ^ 2 = 1 / 6 := by
    rw [hsdef, div_pow, hs]; norm_num
  have hb : -1 / (3 * Real.sqrt 6) = -(2 * s ^ 3) := by
    rw [hsdef]; field_simp; nlinarith [hs]
  rw [hb]
  have : x ^ 3 - x / 2 + 2 * s ^ 3 = (x - s) ^ 2 * (x + 2 * s) := by
    have : x / 2 = 3 * s ^ 2 * x := by rw [hs2]; ring
    rw [this]; ring
  have hp : 0 < (x - s) ^ 2 * (x + 2 * s) := by
    apply mul_pos
    · exact pow_pos (by linarith) 2
    · linarith
  linarith

theorem mdet_PhiZ_gt {z : C2} (hz : Real.pi < sqNorm z) :
    -1 / (3 * Real.sqrt 6) < mdet (PhiZ z) := by
  rw [mdet_PhiZ hz]
  exact cubic_gt (lamTop_gt (k1_sq_lt_one hz))

theorem Sinv_paramE4 {z : C2} (hz : Real.pi < sqNorm z) : Sinv (paramE4 z) = PhiZ z := by
  unfold paramE4
  exact Sinv_stereo_of_mdet_ne (onS4_PhiZ hz) (ne_of_gt (mdet_PhiZ_gt hz))

theorem muOfS_PhiZ {z : C2} (hz : Real.pi < sqNorm z) : muOfS (PhiZ z) = k1OfT (sqNorm z) ^ 2 := by
  have hz0 : 0 < sqNorm z := lt_trans Real.pi_pos hz
  rw [PhiZ_eq_cjg, ← ofSO3_rzSO3 hz0, muOfS_cjg (isOrth_ofSO3 _), muOfS_LamK1 (k1_sq_lt_one hz)]

/-- **P3, in terms of `paramE4`.** -/
theorem rOfMu_paramE4 {z : C2} (hz : Real.pi < sqNorm z) :
    rOfMu (muOfS (Sinv (paramE4 z))) = sqNorm z := by
  rw [Sinv_paramE4 hz, muOfS_PhiZ hz]
  exact rOfMu_k1OfT_sq hz

/-- `Φ(Lz) = A Φ(z) Aᵀ`. -/
theorem PhiZ_L (L : C2 →L[ℝ] C2) (A : SO3) (hL : ∀ z, sqNorm (L z) = sqNorm z)
    (hi : ∀ z, L (Complex.I • z) = Complex.I • L z) (hJ : ∀ z, L (Jq z) = Jq (L z))
    (hx : ∀ z, xh (L z) = Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℝ) (xh z)) (z : C2) :
    PhiZ (L z) = mmul (mmul (ofSO3 A) (PhiZ z)) (mT (ofSO3 A)) := by
  have hR : RzM (L z) = mmul (ofSO3 A) (RzM z) := by
    funext k l
    simp only [RzM, mmul, ofSO3]
    exact EinsteinSmallDiameter.AHClassical.ModelD7Aux1.Rz_L L A hL hi hJ hx z k l
  unfold PhiZ
  rw [hR, hL z, mT_mmul]
  simp only [mmul_assoc']

/-- **P6, in terms of `paramE4`.** -/
theorem rotE4_paramE4 (L : C2 →L[ℝ] C2) (A : SO3) (hL : ∀ z, sqNorm (L z) = sqNorm z)
    (hi : ∀ z, L (Complex.I • z) = Complex.I • L z) (hJ : ∀ z, L (Jq z) = Jq (L z))
    (hx : ∀ z, xh (L z) = Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℝ) (xh z))
    (z : C2) (hz : Real.pi < sqNorm z) : paramE4 (L z) = rotE4 A (paramE4 z) := by
  unfold rotE4
  rw [Sinv_paramE4 hz]
  unfold paramE4
  rw [PhiZ_L L A hL hi hJ hx z]

end EinsteinSmallDiameter.AHBuild.FieldsPAux1
