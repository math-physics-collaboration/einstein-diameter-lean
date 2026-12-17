import EinsteinSmallDiameter.AHClassical.Package

/-!
# Definitions shared by the blocks of the classical derivation

* the coefficient functions of `t`: `kOf` (the modulus with `2K(k) = t`), `Eof`, `qOf`, the squares
  `aSqT, bSqT, cSqT`, the products `abT = ab, bcT = bc, caT = ca` (no square roots)
  and the signed coefficients `aT, bT > 0 > cT`;
* the explicit geometry on `ℂ²`: the metric `gT`, the rotation `Rz`, the body two-forms `omegaT`,
  the triple `WT j = ∑_l R_jl ω̃_l`, the generators `Xgen j`, the one-forms `ξ̃_j^♭ = gT(Xgen j, ·)`
  and their coordinate exterior derivatives `dxiT`, the orthonormal frame `fT`, the constant matrices
  `Sstd`, `Mstd` of the triple and of `dξ^♭` in that frame.
-/

open scoped ComplexConjugate

namespace EinsteinSmallDiameter.AHClassical

open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Construction.AHEndModel

/-! ### Coefficient functions of `t` -/

/-- The modulus `k(t) ∈ (0, 1)` with `2K(k) = t`, for `t > π` (it exists and is unique: block B);
`0` when there is none. -/
noncomputable def kOf (t : ℝ) : ℝ := by
  classical
  exact if h : ∃ k : ℝ, 0 < k ∧ k < 1 ∧ 2 * ellipticK k = t then h.choose else 0

/-- `E(t) = E(k(t))`. -/
noncomputable def Eof (t : ℝ) : ℝ := ellipticE (kOf t)

/-- `q(t) = 1 − k(t)²`. -/
noncomputable def qOf (t : ℝ) : ℝ := 1 - kOf t ^ 2

/-- `a²(t)`. -/
noncomputable def aSqT (t : ℝ) : ℝ := aSq t (Eof t) (qOf t)
/-- `b²(t)`. -/
noncomputable def bSqT (t : ℝ) : ℝ := bSq t (Eof t) (qOf t)
/-- `c²(t)`. -/
noncomputable def cSqT (t : ℝ) : ℝ := cSq t (Eof t) (qOf t)
/-- `ab = t(t − 2E)`. -/
noncomputable def abT (t : ℝ) : ℝ := t * (t - 2 * Eof t)
/-- `bc = −2tE`. -/
noncomputable def bcT (t : ℝ) : ℝ := -2 * t * Eof t
/-- `ca = −2tE + t²q`. -/
noncomputable def caT (t : ℝ) : ℝ := -2 * t * Eof t + t ^ 2 * qOf t
/-- `a = √(a²) > 0`. -/
noncomputable def aT (t : ℝ) : ℝ := Real.sqrt (aSqT t)
/-- `b = √(b²) > 0`. -/
noncomputable def bT (t : ℝ) : ℝ := Real.sqrt (bSqT t)
/-- `c = −√(c²) < 0` ((C2)). -/
noncomputable def cT (t : ℝ) : ℝ := -Real.sqrt (cSqT t)

/-! ### Explicit geometry on `ℂ²` -/

/-- The classical metric at `z` on two vectors, with the coefficients at `t = |z|²`. -/
noncomputable def gT (z v w : C2) : ℝ := classicalMetric (Eof (sqNorm z)) (qOf (sqNorm z)) z v w

/-- The rotation `R(z) = Ad(U_z)`, `U_z = [[z₁, −z̄₂], [z₂, z̄₁]]/|z|`; third column `xh z / |z|²`. -/
noncomputable def Rz (z : C2) : Matrix (Fin 3) (Fin 3) ℝ :=
  (sqNorm z)⁻¹ • !![(z.1 ^ 2 - z.2 ^ 2).re, (z.1 ^ 2 - z.2 ^ 2).im, 2 * (z.1 * conj z.2).re;
    -(z.1 ^ 2 + z.2 ^ 2).im, (z.1 ^ 2 + z.2 ^ 2).re, -2 * (z.1 * conj z.2).im;
    -2 * (z.1 * z.2).re, -2 * (z.1 * z.2).im, Complex.normSq z.1 - Complex.normSq z.2]

/-- `(α ∧ β)(v, w) = α(v)β(w) − α(w)β(v)` for one-forms given as functions. -/
def wedge11 (α β : C2 → ℝ) (v w : C2) : ℝ := α v * β w - α w * β v

/-- The body two-forms (`ω̃₁ = a ds∧σ₁ − bc σ₂∧σ₃` and cyclically, `ds = −(b/t) dt`), written
with the products only: `ω̃₁ = −(ab/t) dt∧σ₁ − bc σ₂∧σ₃`, `ω̃₂ = −(b²/t) dt∧σ₂ − ca σ₃∧σ₁`,
`ω̃₃ = −(bc/t) dt∧σ₃ − ab σ₁∧σ₂`. -/
noncomputable def omegaT (l : Fin 3) (z v w : C2) : ℝ :=
  let t := sqNorm z
  ![-(abT t / t) * wedge11 (dtF z) (sigma1 z) v w - bcT t * wedge11 (sigma2 z) (sigma3 z) v w,
    -(bSqT t / t) * wedge11 (dtF z) (sigma2 z) v w - caT t * wedge11 (sigma3 z) (sigma1 z) v w,
    -(bcT t / t) * wedge11 (dtF z) (sigma3 z) v w - abT t * wedge11 (sigma1 z) (sigma2 z) v w] l

/-- The explicit hyperkähler triple `W̃_j = ∑_l R_jl ω̃_l` on `{|z|² > π}`. -/
noncomputable def WT (j : Fin 3) (z v w : C2) : ℝ := ∑ l, Rz z j l * omegaT l z v w

/-- The generator of `s ↦ rot (rotSO3 j s)` lifted to `ℂ²`: `Xgen j z = (i/2) P_j z` with the Pauli
matrices `P_j` (`L_s = cos(s/2) + i sin(s/2) P_j` has `Ad(L_s) = rotAxis j s`). -/
noncomputable def Xgen (j : Fin 3) (z : C2) : C2 :=
  ![(Complex.I * z.2 / 2, Complex.I * z.1 / 2), (z.2 / 2, -z.1 / 2),
    (Complex.I * z.1 / 2, -(Complex.I * z.2) / 2)] j

/-- The one-form `ξ̃_j^♭(z)(w) = g(Xgen j z, w)`. -/
noncomputable def xiFlatT (j : Fin 3) (z w : C2) : ℝ := gT z (Xgen j z) w

/-- The coordinate exterior derivative of `ξ̃_j^♭`: `dα(v, w) = ∂_v(α(w)) − ∂_w(α(v))` (constant vectors). -/
noncomputable def dxiT (j : Fin 3) (z v w : C2) : ℝ :=
  fderiv ℝ (fun z' ↦ xiFlatT j z' w) z v - fderiv ℝ (fun z' ↦ xiFlatT j z' v) z w

/-- The vector fields `e_l = −∑_j R_jl Xgen j` dual to `σ_l` (`σ_m(e_l) = δ_lm`, `dt(e_l) = 0`). -/
noncomputable def eT (l : Fin 3) (z : C2) : C2 := -∑ j, Rz z j l • Xgen j z

/-- The orthonormal frame dual to the coframe `(ds, aσ₁, bσ₂, cσ₃)`: `f₀ = −z/(2b)`, `f_l = e_l / a_l`. -/
noncomputable def fT (a : Fin 4) (z : C2) : C2 :=
  let t := sqNorm z
  ![(-(2 * bT t)⁻¹) • z, (aT t)⁻¹ • eT 0 z, (bT t)⁻¹ • eT 1 z, (cT t)⁻¹ • eT 2 z] a

/-- The antisymmetric unit matrix `E_pq − E_qp`. -/
def unitAlt (p q : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ := fun a b ↦
  if a = p ∧ b = q then 1 else if a = q ∧ b = p then -1 else 0

/-- The constant body triple in the frame: `S₁ = e⁰¹ − e²³`, `S₂ = e⁰² − e³¹`, `S₃ = e⁰³ − e¹²`. -/
def Sstd (l : Fin 3) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![unitAlt 0 1 - unitAlt 2 3, unitAlt 0 2 - unitAlt 3 1, unitAlt 0 3 - unitAlt 1 2] l

/-- `μ₁ = (a² − b² − c²)/(bc)`, `μ₂ = (b² − c² − a²)/(ca)`, `μ₃ = (c² − a² − b²)/(ab)`. -/
noncomputable def muT (l : Fin 3) (t : ℝ) : ℝ :=
  ![(aSqT t - bSqT t - cSqT t) / bcT t, (bSqT t - cSqT t - aSqT t) / caT t,
    (cSqT t - aSqT t - bSqT t) / abT t] l

/-- `dξ^♭` in the frame (at `R = 1`): `M_l = (μ_l + 2) e^{0l} + μ_l e^{mn}`, `(l, m, n)` cyclic. -/
noncomputable def Mstd (l : Fin 3) (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![(muT 0 t + 2) • unitAlt 0 1 + muT 0 t • unitAlt 2 3,
    (muT 1 t + 2) • unitAlt 0 2 + muT 1 t • unitAlt 3 1,
    (muT 2 t + 2) • unitAlt 0 3 + muT 2 t • unitAlt 1 2] l

/-- The volume coefficient `√det g = −16 a b² c / t² = 32 E (t − 2E)` (`du₀∧du₁∧du₂∧du₃`). -/
noncomputable def volCoefT (t : ℝ) : ℝ := 32 * Eof t * (t - 2 * Eof t)

/-- The Taub–NUT model metric as a coordinate matrix. -/
noncomputable def gTNmat (z : C2) : Fin 4 → Fin 4 → ℝ := fun a b ↦ gTN z (basis a) (basis b)

/-- The classical metric as a coordinate matrix. -/
noncomputable def gTmat (z : C2) : Fin 4 → Fin 4 → ℝ := fun a b ↦ gT z (basis a) (basis b)

/-- The explicit triple as a coordinate matrix. -/
noncomputable def WTmat (j : Fin 3) (z : C2) : Fin 4 → Fin 4 → ℝ := fun a b ↦ WT j z (basis a) (basis b)

/-- The Taub–NUT model triple as a coordinate matrix. -/
noncomputable def WTNmat (j : Fin 3) (z : C2) : Fin 4 → Fin 4 → ℝ := fun a b ↦ WTN j z (basis a) (basis b)

/-- The explicit lift `L_s = cos(s/2) + i sin(s/2) P_j ∈ SU(2)` of `rotSO3 j s`, acting on `ℂ²`. -/
noncomputable def Ls (j : Fin 3) (s : ℝ) (z : C2) : C2 :=
  (Real.cos (s / 2) : ℂ) • z + (2 * Real.sin (s / 2) : ℂ) • Xgen j z

end EinsteinSmallDiameter.AHClassical
