import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxPoly


/-!
# `DPoly`: differentiable functions with polynomially bounded value and derivatives (helper for `coordLap_close`)
-/

open scoped ContDiff ComplexConjugate

namespace EinsteinSmallDiameter.Construction.AHEndAux
open EinsteinSmallDiameter.Construction AHEndModel

theorem PolyB.congr {T : ℝ} {φ ψ : C2 → ℝ} (h : ∀ z, T < sqNorm z → φ z = ψ z) (hφ : PolyB T φ) :
    PolyB T ψ := by
  obtain ⟨C, N, hC⟩ := hφ
  exact ⟨C, N, fun z hz => by rw [← h z hz]; exact hC z hz⟩

/-- Differentiable on `t > T`, with `φ` and the derivatives `∂_i φ` polynomially bounded. -/
def DPoly (T : ℝ) (φ : C2 → ℝ) : Prop :=
  (∀ z, T < sqNorm z → DifferentiableAt ℝ φ z) ∧ PolyB T φ ∧ ∀ i, PolyB T (fun z => fderiv ℝ φ z (basis i))

theorem DPoly.poly {T : ℝ} {φ : C2 → ℝ} (h : DPoly T φ) : PolyB T φ := h.2.1

theorem DPoly.const (T a : ℝ) : DPoly T (fun _ => a) :=
  ⟨fun _ _ => differentiableAt_const _, PolyB.const T a, fun i => by simpa using PolyB.const T 0⟩

theorem DPoly.add {T : ℝ} (hT : 1 ≤ T) {φ ψ : C2 → ℝ} (h1 : DPoly T φ) (h2 : DPoly T ψ) :
    DPoly T (fun z => φ z + ψ z) := by
  refine ⟨fun z hz => (h1.1 z hz).add (h2.1 z hz), h1.2.1.add hT h2.2.1, fun i => ?_⟩
  refine PolyB.congr (φ := fun z => fderiv ℝ φ z (basis i) + fderiv ℝ ψ z (basis i)) (fun z hz => ?_)
    ((h1.2.2 i).add hT (h2.2.2 i))
  exact ((h1.1 z hz).hasFDerivAt.add (h2.1 z hz).hasFDerivAt).fderiv ▸ rfl

theorem DPoly.neg {T : ℝ} {φ : C2 → ℝ} (h : DPoly T φ) : DPoly T (fun z => -φ z) := by
  refine ⟨fun z hz => (h.1 z hz).neg, h.2.1.neg, fun i => ?_⟩
  refine PolyB.congr (φ := fun z => -fderiv ℝ φ z (basis i)) (fun z hz => ?_) ((h.2.2 i).neg)
  exact ((h.1 z hz).hasFDerivAt.neg).fderiv ▸ rfl

theorem DPoly.mul {T : ℝ} (hT : 1 ≤ T) {φ ψ : C2 → ℝ} (h1 : DPoly T φ) (h2 : DPoly T ψ) :
    DPoly T (fun z => φ z * ψ z) := by
  refine ⟨fun z hz => (h1.1 z hz).mul (h2.1 z hz), h1.2.1.mul h2.2.1, fun i => ?_⟩
  refine PolyB.congr (φ := fun z => φ z * fderiv ℝ ψ z (basis i) + ψ z * fderiv ℝ φ z (basis i)) (fun z hz => ?_)
    ((h1.2.1.mul (h2.2.2 i)).add hT (h2.2.1.mul (h1.2.2 i)))
  have := ((h1.1 z hz).hasFDerivAt.mul (h2.1 z hz).hasFDerivAt).fderiv
  rw [show (fun w => φ w * ψ w) = φ * ψ from rfl, this]; simp [add_comm]

theorem DPoly.congr {T : ℝ} {φ ψ : C2 → ℝ} (h : ∀ z, T < sqNorm z → φ z = ψ z) (hφ : DPoly T φ) :
    DPoly T ψ := by
  have hopen : IsOpen {w : C2 | T < sqNorm w} := isOpen_lt continuous_const sqNorm_cont
  have hev : ∀ z, T < sqNorm z → φ =ᶠ[nhds z] ψ := fun z hz => by
    filter_upwards [hopen.mem_nhds hz] with w hw using h w hw
  refine ⟨fun z hz => (hφ.1 z hz).congr_of_eventuallyEq (hev z hz).symm, hφ.2.1.congr h, fun i => ?_⟩
  exact PolyB.congr (fun z hz => by rw [(hev z hz).fderiv_eq]) (hφ.2.2 i)

theorem ucoord_abs_le {z : C2} (j : Fin 4) (ht : 1 ≤ sqNorm z) : |ucoord j z| ≤ sqNorm z := by
  refine abs_le_of_sq_le_sqNorm ht ?_
  rw [sqNorm_eq_sum]
  exact Finset.single_le_sum (f := fun i : Fin 4 => ucoord i z ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)

theorem DPoly.coord {T : ℝ} (hT : 1 ≤ T) (j : Fin 4) : DPoly T (fun z => ucoord j z) := by
  have e : (fun w => ucoord j w) = ⇑(ucoordCLM j) := funext fun w => (ucoordCLM_apply j w).symm
  have hd : ∀ z, DifferentiableAt ℝ (fun w => ucoord j w) z := fun z => by
    rw [e]; exact (ucoordCLM j).differentiableAt
  refine ⟨fun z _ => hd z, ⟨1, 1, fun z hz => ?_⟩, fun i => ?_⟩
  · have := ucoord_abs_le j (show 1 ≤ sqNorm z by linarith)
    have hs := sqNorm_nonneg' z
    simp only [pow_one, one_mul]; linarith
  · refine ⟨1, 0, fun z hz => ?_⟩
    dsimp only
    rw [e, (ucoordCLM j).fderiv, ucoordCLM_basis]
    split_ifs <;> simp

theorem DPoly.tt {T : ℝ} (hT : 1 ≤ T) : DPoly T (fun z => sqNorm z) := by
  refine ⟨fun z _ => (hasFDerivAt_sqNorm z).differentiableAt, ⟨1, 1, fun z hz => ?_⟩, fun i => ?_⟩
  · have hs := sqNorm_nonneg' z
    rw [abs_of_nonneg hs]; simp; linarith
  · refine ⟨2, 1, fun z hz => ?_⟩
    dsimp only
    rw [show (fun z => sqNorm z) = sqNorm from rfl, fderiv_sqNorm_basis]
    have := ucoord_abs_le i (show 1 ≤ sqNorm z by linarith)
    rw [abs_mul]; simp; nlinarith [abs_nonneg (ucoord i z)]

/-- Inverse of a `DPoly` function bounded below by `1` in absolute value. -/
theorem DPoly.inv {T : ℝ} {φ : C2 → ℝ} (h : DPoly T φ) (hlow : ∀ z, T < sqNorm z → 1 ≤ |φ z|) :
    DPoly T (fun z => (φ z)⁻¹) := by
  have hne : ∀ z, T < sqNorm z → φ z ≠ 0 := fun z hz h0 => by
    have := hlow z hz; rw [h0] at this; simp at this; linarith
  have hd : ∀ z, T < sqNorm z → HasFDerivAt (fun w => (φ w)⁻¹)
      ((-((φ z) ^ 2)⁻¹) • fderiv ℝ φ z) z := fun z hz =>
    (hasDerivAt_inv (hne z hz)).comp_hasFDerivAt z (h.1 z hz).hasFDerivAt
  refine ⟨fun z hz => (hd z hz).differentiableAt, ⟨1, 0, fun z hz => ?_⟩, fun i => ?_⟩
  · simp only [pow_zero, mul_one, abs_inv]
    exact inv_le_one_of_one_le₀ (hlow z hz)
  · obtain ⟨C, N, hC⟩ := h.2.2 i
    refine ⟨C, N, fun z hz => ?_⟩
    dsimp only
    rw [(hd z hz).fderiv]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, abs_mul, abs_neg, abs_inv, abs_pow]
    have h1 := hlow z hz
    have h2 : 1 ≤ |φ z| ^ 2 := one_le_pow₀ h1
    have h3 : (|φ z| ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2
    calc (|φ z| ^ 2)⁻¹ * |fderiv ℝ φ z (basis i)| ≤ 1 * |fderiv ℝ φ z (basis i)| :=
          mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hC z hz

end EinsteinSmallDiameter.Construction.AHEndAux
