import EinsteinSmallDiameter.AHBuild.Defs
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fin.Tuple.Sort

/-!
# G-spec, part (i): spectral normal form `S = Q Λ(√μ) Qᵀ` (helpers for `AHBuild/Spectral.lean`)

Route: `Matrix.IsHermitian.spectral_theorem` gives `S = U diag(e) Uᵀ` with `U` orthogonal; reorder the
columns by `Tuple.sortDesc e` (so `e₀ ≥ e₁ ≥ e₂`), replace `V` by `−V` if `det V = −1`; the invariants
`Σe = tr S = 0`, `Σe² = tr S² = 1`, `Πe = det S` and the ordering identify `diag(e)` with `Λ(√μ(S))`:
`e₀ = λ₁ = lamTopOfDet (det S)` (the unique root `> 1/√6` of `x³ − x/2 = det S`), `e₁ − e₂ = 2α√μ`.
-/

open EinsteinSmallDiameter.Construction
open scoped Matrix

namespace EinsteinSmallDiameter.AHBuild.SpectralAux2

/-- `a = 1/√6` is positive with `a² = 1/6`. -/
theorem inv_sqrt6_facts : 0 < 1 / Real.sqrt 6 ∧ (1 / Real.sqrt 6) ^ 2 = 1 / 6 := by
  have h6 : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨by positivity, ?_⟩
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  norm_num

/-- Uniqueness of the root of `x³ − x/2 = d` on `(1/√6, ∞)`. -/
theorem lamTopOfDet_eq' {x d : ℝ} (hx : 1 / Real.sqrt 6 < x) (h : x ^ 3 - x / 2 = d) :
    lamTopOfDet d = x := by
  obtain ⟨ha0, ha2⟩ := inv_sqrt6_facts
  have hex : ∃ y : ℝ, 1 / Real.sqrt 6 < y ∧ y ^ 3 - y / 2 = d := ⟨x, hx, h⟩
  unfold lamTopOfDet
  rw [dif_pos hex]
  obtain ⟨hy, hyd⟩ := hex.choose_spec
  have hfac : (hex.choose - x) * (hex.choose ^ 2 + x * hex.choose + x ^ 2 - 1 / 2) = 0 := by
    linear_combination hyd - h
  have hpos : 0 < hex.choose ^ 2 + x * hex.choose + x ^ 2 - 1 / 2 := by
    nlinarith [mul_lt_mul'' hx hy ha0.le ha0.le, mul_lt_mul'' hx hx ha0.le ha0.le,
      mul_lt_mul'' hy hy ha0.le ha0.le]
  rcases mul_eq_zero.mp hfac with h0 | h0
  · linarith
  · linarith

/-- The scalar part: three ordered numbers with sum `0`, sum of squares `1` and product `D > −1/(3√6)`
are `λ₁ = x > 1/√6` (a root of `x³ − x/2 = D`) and `−x/2 ± α√μ`, `μ = 4/3 − 2x² ∈ [0, 1)`. -/
theorem eig_facts {x y z D : ℝ} (hxy : y ≤ x) (hyz : z ≤ y) (hs : x + y + z = 0)
    (hq : x ^ 2 + y ^ 2 + z ^ 2 = 1) (hd : x * y * z = D) (hD : -1 / (3 * Real.sqrt 6) < D) :
    1 / Real.sqrt 6 < x ∧ x ^ 3 - x / 2 = D ∧ 0 ≤ 4 / 3 - 2 * x ^ 2 ∧ 4 / 3 - 2 * x ^ 2 < 1 ∧
      y = -x / 2 + alphaC * Real.sqrt (4 / 3 - 2 * x ^ 2) ∧
      z = -x / 2 - alphaC * Real.sqrt (4 / 3 - 2 * x ^ 2) := by
  obtain ⟨ha0, ha2⟩ := inv_sqrt6_facts
  have hyz' : y * z = x ^ 2 - 1 / 2 := by
    linear_combination ((y + z - x) / 2) * hs - (1 / 2) * hq
  have hcube : x ^ 3 - x / 2 = D := by
    rw [← hd]
    linear_combination (-x) * hyz'
  have hx0 : 0 ≤ x := by linarith
  have hx2 : 1 / 6 ≤ x ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hxy) (sub_nonneg.2 (hyz.trans hxy))]
  have hxa : 1 / Real.sqrt 6 < x := by
    by_contra hcon
    push_neg at hcon
    have hle : x ^ 2 ≤ (1 / Real.sqrt 6) ^ 2 := by
      nlinarith [mul_le_mul hcon hcon hx0 ha0.le]
    have hxeq2 : x ^ 2 = 1 / 6 := by linarith
    have hxeq : x = 1 / Real.sqrt 6 := by
      have hfac : (x - 1 / Real.sqrt 6) * (x + 1 / Real.sqrt 6) = 0 := by
        linear_combination hxeq2 - ha2
      rcases mul_eq_zero.mp hfac with h0 | h0
      · linarith
      · linarith
    have hDv : D = -1 / (3 * Real.sqrt 6) := by
      rw [← hcube, hxeq]
      have h3 : (1 / Real.sqrt 6) ^ 3 = (1 / Real.sqrt 6) ^ 2 * (1 / Real.sqrt 6) := by ring
      rw [h3, ha2]
      ring
    linarith
  have hμ0 : 0 ≤ 4 / 3 - 2 * x ^ 2 := by
    have : y + z = -x := by linarith
    nlinarith [sq_nonneg (y - z)]
  have hμ1 : 4 / 3 - 2 * x ^ 2 < 1 := by
    nlinarith [mul_lt_mul'' hxa hxa ha0.le ha0.le]
  set w := alphaC * Real.sqrt (4 / 3 - 2 * x ^ 2) with hw
  have hα2 : alphaC ^ 2 = 3 / 8 := by
    unfold alphaC
    rw [Real.sq_sqrt (by norm_num)]
  have hw0 : 0 ≤ w := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hw2 : w ^ 2 = 3 / 8 * (4 / 3 - 2 * x ^ 2) := by
    rw [hw, mul_pow, hα2, Real.sq_sqrt hμ0]
  have hd2 : (y - z) ^ 2 = (2 * w) ^ 2 := by
    have : y + z = -x := by linarith
    have e1 : (y - z) ^ 2 = (y + z) ^ 2 - 4 * (y * z) := by ring
    rw [e1, this, hyz', mul_pow, hw2]
    ring
  have hdiff : y - z = 2 * w := by
    have hfac : (y - z - 2 * w) * (y - z + 2 * w) = 0 := by linear_combination hd2
    rcases mul_eq_zero.mp hfac with h0 | h0
    · linarith
    · have : y - z = 0 := by linarith
      linarith
  refine ⟨hxa, hcube, hμ0, hμ1, ?_, ?_⟩
  · linarith
  · linarith

/-- Entries of `M diag(d) Mᵀ`. -/
theorem conj_diag_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ) (i j : Fin 3) :
    (M * Matrix.diagonal d * Mᵀ) i j = ∑ m, M i m * d m * M j m := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]

/-- Orthogonal diagonalisation with ordered eigenvalues and `det = 1`. -/
theorem exists_orth_diag {S : M3} (hsym : ∀ i j, S i j = S j i) :
    ∃ (V : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ), Vᵀ * V = 1 ∧ V.det = 1 ∧ d 1 ≤ d 0 ∧
      d 2 ≤ d 1 ∧ Matrix.of S = V * Matrix.diagonal d * Vᵀ := by
  have hA : (Matrix.of S).IsHermitian := by
    ext i j
    rw [Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply, Matrix.of_apply]
    exact hsym j i
  have hspec := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hUU := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  set U : Matrix (Fin 3) (Fin 3) ℝ := (hA.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ) with hUdef
  have hstar : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  set e : Fin 3 → ℝ := hA.eigenvalues with hedef
  have hcomp : (RCLike.ofReal ∘ e : Fin 3 → ℝ) = e := by
    funext i
    simp
  rw [hcomp, hstar] at hspec
  rw [hstar] at hUU
  set σ : Equiv.Perm (Fin 3) := Tuple.sortDesc e with hσ
  have hanti : Antitone (e ∘ σ) := Tuple.antitone_sortDesc e
  set V0 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i m => U i (σ m) with hV0
  have hV0V0 : V0ᵀ * V0 = 1 := by
    ext m n
    have h := congrFun (congrFun hUU (σ m)) (σ n)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
    simp only [hV0, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
      h, σ.injective.eq_iff]
  have hconj : V0 * Matrix.diagonal (e ∘ σ) * V0ᵀ = U * Matrix.diagonal e * Uᵀ := by
    ext i j
    rw [conj_diag_apply, conj_diag_apply]
    simp only [hV0, Matrix.of_apply, Function.comp_apply]
    exact Equiv.sum_comp σ (fun m => U i m * e m * U j m)
  have hdet2 : V0.det * V0.det = 1 := by
    have := congrArg Matrix.det hV0V0
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  have h10 : (e ∘ σ) 1 ≤ (e ∘ σ) 0 := hanti (by decide)
  have h21 : (e ∘ σ) 2 ≤ (e ∘ σ) 1 := hanti (by decide)
  rcases mul_self_eq_one_iff.mp hdet2 with hd | hd
  · exact ⟨V0, e ∘ σ, hV0V0, hd, h10, h21, by rw [hspec, hconj]⟩
  · refine ⟨-V0, e ∘ σ, ?_, ?_, h10, h21, ?_⟩
    · rw [Matrix.transpose_neg, neg_mul_neg, hV0V0]
    · rw [Matrix.det_neg, hd]
      norm_num
    · rw [hspec, ← hconj, Matrix.transpose_neg, neg_mul, neg_mul, mul_neg, neg_neg]

/-- `tr (V X Vᵀ) = tr X` for `VᵀV = 1`. -/
theorem trace_conj {V : Matrix (Fin 3) (Fin 3) ℝ} (hVV : Vᵀ * V = 1) (X : Matrix (Fin 3) (Fin 3) ℝ) :
    (V * (X * Vᵀ)).trace = X.trace := by
  rw [Matrix.trace_mul_comm, Matrix.mul_assoc, hVV, Matrix.mul_one]

/-- The invariants `tr S`, `tr S²`, `det S` of `S = V diag(d) Vᵀ` (`VᵀV = 1`). -/
theorem invariants {S : M3} {V : Matrix (Fin 3) (Fin 3) ℝ} {d : Fin 3 → ℝ} (hVV : Vᵀ * V = 1)
    (hS : Matrix.of S = V * Matrix.diagonal d * Vᵀ) :
    mtr S = d 0 + d 1 + d 2 ∧ mtr (mmul S S) = d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 ∧
      mdet S = d 0 * d 1 * d 2 := by
  have htrS : mtr S = (Matrix.of S).trace := by simp [mtr, Matrix.trace]
  have htrSS : mtr (mmul S S) = (Matrix.of S * Matrix.of S).trace := by
    simp [mtr, mmul, Matrix.trace, Matrix.mul_apply]
  have hdetS : mdet S = (Matrix.of S).det := rfl
  have hSS : Matrix.of S * Matrix.of S = V * (Matrix.diagonal (fun i => d i * d i) * Vᵀ) := by
    rw [hS]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᵀ V, hVV, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal d),
      Matrix.diagonal_mul_diagonal]
  refine ⟨?_, ?_, ?_⟩
  · rw [htrS, hS, Matrix.mul_assoc, trace_conj hVV, Matrix.trace_diagonal, Fin.sum_univ_three]
  · rw [htrSS, hSS, trace_conj hVV, Matrix.trace_diagonal, Fin.sum_univ_three]
    ring
  · rw [hdetS, hS, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_three]
    have h1 := congrArg Matrix.det hVV
    rw [Matrix.det_mul, Matrix.det_one] at h1
    linear_combination (d 0 * d 1 * d 2) * h1

/-- **Assembly of G-spec (i).** On `S⁴ ∩ Y`: `λ₁` is the root `> 1/√6`, `μ ∈ [0, 1)`, and
`S = Q Λ(√μ) Qᵀ` with `Q ∈ SO(3)`. -/
theorem spectral_main {S : M3} (hsym : ∀ i j, S i j = S j i) (htr : mtr S = 0)
    (hn : mtr (mmul S S) = 1) (hdet : -1 / (3 * Real.sqrt 6) < mdet S) :
    (1 / Real.sqrt 6 < lamTopOfDet (mdet S) ∧
      lamTopOfDet (mdet S) ^ 3 - lamTopOfDet (mdet S) / 2 = mdet S) ∧
    (0 ≤ muOfS S ∧ muOfS S < 1) ∧
    ∃ Q : SO3, S = mmul (mmul (ofSO3 Q) (LamK1 (Real.sqrt (muOfS S)))) (mT (ofSO3 Q)) := by
  obtain ⟨V, d, hVV, hVdet, h10, h21, hS⟩ := exists_orth_diag hsym
  obtain ⟨i1, i2, i3⟩ := invariants hVV hS
  obtain ⟨hxa, hcube, hμ0, hμ1, hy, hz⟩ :=
    eig_facts h10 h21 (by rw [← i1]; exact htr) (by rw [← i2]; exact hn) i3.symm hdet
  have hlam : lamTopOfDet (mdet S) = d 0 := lamTopOfDet_eq' hxa hcube
  have hmu : muOfS S = 4 / 3 - 2 * d 0 ^ 2 := by
    unfold muOfS
    rw [hlam]
  refine ⟨⟨by rw [hlam]; exact hxa, by rw [hlam]; exact hcube⟩,
    ⟨by rw [hmu]; exact hμ0, by rw [hmu]; exact hμ1⟩, ?_⟩
  have hVmem : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
    exact ⟨hVV, hVdet⟩
  refine ⟨⟨V, hVmem⟩, ?_⟩
  have hx0 : 0 ≤ d 0 := by
    have := inv_sqrt6_facts.1
    linarith
  have hlt : lamTop (4 / 3 - 2 * d 0 ^ 2) = d 0 := by
    unfold lamTop
    have : 2 / 3 - (4 / 3 - 2 * d 0 ^ 2) / 2 = d 0 ^ 2 := by ring
    rw [this, Real.sqrt_sq hx0]
  have hL : LamK1 (Real.sqrt (muOfS S)) = mdiag (d 0) (d 1) (d 2) := by
    unfold LamK1
    rw [hmu, Real.sq_sqrt hμ0, hlt, hy, hz]
  rw [hL]
  funext i j
  have hij := congrFun (congrFun hS i) j
  rw [Matrix.of_apply, conj_diag_apply] at hij
  rw [hij]
  simp [mmul, mdiag, mT, ofSO3, Fin.sum_univ_three]

end EinsteinSmallDiameter.AHBuild.SpectralAux2
