import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxModelPoly

open scoped ContDiff ComplexConjugate Matrix

/-!
# `DPoly2`: second-order polynomial bounds, and the Taub-NUT model (helper file for `coordRiem_close`)

`DPoly2 T φ`: `φ` differentiable on `t > T`, polynomially bounded, and every `∂_i φ` is `DPoly`. Closed under the usual
operations; the entries of `GTN` are `DPoly2` for `T ≥ 3` (so the second derivatives of the model are polynomially bounded).
-/

namespace EinsteinSmallDiameter.Construction.AHEndAux
open EinsteinSmallDiameter.Construction AHEndModel

/-- Twice differentiable, with `φ`, `∂φ`, `∂∂φ` polynomially bounded (the derivatives being differentiable). -/
def DPoly2 (T : ℝ) (φ : C2 → ℝ) : Prop :=
  (∀ z, T < sqNorm z → DifferentiableAt ℝ φ z) ∧ PolyB T φ ∧ ∀ i, DPoly T (fun z => fderiv ℝ φ z (basis i))

theorem DPoly2.toDPoly {T : ℝ} {φ : C2 → ℝ} (h : DPoly2 T φ) : DPoly T φ := ⟨h.1, h.2.1, fun i => (h.2.2 i).poly⟩

theorem DPoly2.const (T a : ℝ) : DPoly2 T (fun _ => a) :=
  ⟨fun _ _ => differentiableAt_const _, PolyB.const T a, fun i => by simpa using DPoly.const T 0⟩

theorem DPoly2.congr {T : ℝ} {φ ψ : C2 → ℝ} (h : ∀ z, T < sqNorm z → φ z = ψ z) (hφ : DPoly2 T φ) :
    DPoly2 T ψ := by
  have hopen : IsOpen {w : C2 | T < sqNorm w} := isOpen_lt continuous_const sqNorm_cont
  have hev : ∀ z, T < sqNorm z → φ =ᶠ[nhds z] ψ := fun z hz => by
    filter_upwards [hopen.mem_nhds hz] with w hw using h w hw
  refine ⟨fun z hz => (hφ.1 z hz).congr_of_eventuallyEq (hev z hz).symm, hφ.2.1.congr h, fun i => ?_⟩
  exact DPoly.congr (fun z hz => by rw [(hev z hz).fderiv_eq]) (hφ.2.2 i)

theorem DPoly2.add {T : ℝ} (hT : 1 ≤ T) {φ ψ : C2 → ℝ} (h1 : DPoly2 T φ) (h2 : DPoly2 T ψ) :
    DPoly2 T (fun z => φ z + ψ z) := by
  refine ⟨fun z hz => (h1.1 z hz).add (h2.1 z hz), h1.2.1.add hT h2.2.1, fun i => ?_⟩
  refine DPoly.congr (φ := fun z => fderiv ℝ φ z (basis i) + fderiv ℝ ψ z (basis i)) (fun z hz => ?_)
    ((h1.2.2 i).add hT (h2.2.2 i))
  exact ((h1.1 z hz).hasFDerivAt.add (h2.1 z hz).hasFDerivAt).fderiv ▸ rfl

theorem DPoly2.neg {T : ℝ} {φ : C2 → ℝ} (h : DPoly2 T φ) : DPoly2 T (fun z => -φ z) := by
  refine ⟨fun z hz => (h.1 z hz).neg, h.2.1.neg, fun i => ?_⟩
  refine DPoly.congr (φ := fun z => -fderiv ℝ φ z (basis i)) (fun z hz => ?_) ((h.2.2 i).neg)
  exact ((h.1 z hz).hasFDerivAt.neg).fderiv ▸ rfl

theorem DPoly2.mul {T : ℝ} (hT : 1 ≤ T) {φ ψ : C2 → ℝ} (h1 : DPoly2 T φ) (h2 : DPoly2 T ψ) :
    DPoly2 T (fun z => φ z * ψ z) := by
  refine ⟨fun z hz => (h1.1 z hz).mul (h2.1 z hz), h1.2.1.mul h2.2.1, fun i => ?_⟩
  refine DPoly.congr (φ := fun z => φ z * fderiv ℝ ψ z (basis i) + ψ z * fderiv ℝ φ z (basis i)) (fun z hz => ?_)
    ((h1.toDPoly.mul hT (h2.2.2 i)).add hT (h2.toDPoly.mul hT (h1.2.2 i)))
  have := ((h1.1 z hz).hasFDerivAt.mul (h2.1 z hz).hasFDerivAt).fderiv
  rw [show (fun w => φ w * ψ w) = φ * ψ from rfl, this]; simp [add_comm]

theorem DPoly2.coord {T : ℝ} (hT : 1 ≤ T) (j : Fin 4) : DPoly2 T (fun z => ucoord j z) := by
  have e : (fun w => ucoord j w) = ⇑(ucoordCLM j) := funext fun w => (ucoordCLM_apply j w).symm
  have h1 := DPoly.coord hT j
  refine ⟨h1.1, h1.2.1, fun i => ?_⟩
  refine DPoly.congr (φ := fun _ => if i = j then (1:ℝ) else 0) (fun z hz => ?_) (DPoly.const T _)
  rw [e, (ucoordCLM j).fderiv, ucoordCLM_basis]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

theorem DPoly2.tt {T : ℝ} (hT : 1 ≤ T) : DPoly2 T (fun z => sqNorm z) := by
  have h1 := DPoly.tt hT
  refine ⟨h1.1, h1.2.1, fun i => ?_⟩
  refine DPoly.congr (φ := fun z => 2 * ucoord i z) (fun z hz => ?_)
    ((DPoly.const T 2).mul hT (DPoly.coord hT i))
  rw [show (fun z => sqNorm z) = sqNorm from rfl, fderiv_sqNorm_basis]

theorem DPoly2.inv {T : ℝ} (hT : 1 ≤ T) {φ : C2 → ℝ} (h : DPoly2 T φ) (hlow : ∀ z, T < sqNorm z → 1 ≤ |φ z|) :
    DPoly2 T (fun z => (φ z)⁻¹) := by
  have hne : ∀ z, T < sqNorm z → φ z ≠ 0 := fun z hz h0 => by
    have := hlow z hz; rw [h0] at this; simp at this; linarith
  have hd : ∀ z, T < sqNorm z → HasFDerivAt (fun w => (φ w)⁻¹)
      ((-((φ z) ^ 2)⁻¹) • fderiv ℝ φ z) z := fun z hz =>
    (hasDerivAt_inv (hne z hz)).comp_hasFDerivAt z (h.1 z hz).hasFDerivAt
  have h1 := DPoly.inv h.toDPoly hlow
  refine ⟨h1.1, h1.2.1, fun i => ?_⟩
  have hsq : DPoly T (fun z => (φ z * φ z)⁻¹) :=
    DPoly.inv (h.toDPoly.mul hT h.toDPoly) (fun z hz => by
      have := hlow z hz
      rw [abs_mul]
      nlinarith [abs_nonneg (φ z)])
  refine DPoly.congr (φ := fun z => -((φ z * φ z)⁻¹ * fderiv ℝ φ z (basis i))) (fun z hz => ?_)
    ((hsq.mul hT (h.2.2 i)).neg)
  rw [(hd z hz).fderiv]
  simp [sq]


theorem DPoly2.tent {T : ℝ} (hT : 3 ≤ T) (k a : Fin 4) : DPoly2 T (fun z => Tent k a z) := by
  have h1 : (1:ℝ) ≤ T := by linarith
  unfold Tent
  by_cases hk : k = 3
  · simp only [hk, ite_true]
    have hinv : DPoly2 T (fun z => (sqNorm z)⁻¹) :=
      (DPoly2.tt h1).inv h1 (fun z hz => by
        have hs := sqNorm_nonneg' z
        rw [abs_of_nonneg hs]; linarith)
    exact (((DPoly2.const T 4).mul h1 hinv).mul h1 (DPoly2.const T _)).mul h1 (DPoly2.coord h1 _)
  · simp only [hk, ite_false]
    exact (((DPoly2.const T 2).mul h1 (DPoly2.const T _)).mul h1 (DPoly2.coord h1 _))

theorem DPoly2.vv {T : ℝ} (hT : 3 ≤ T) : DPoly2 T (fun z => Vfun z) := by
  have h1 : (1:ℝ) ≤ T := by linarith
  have hinv : DPoly2 T (fun z => (sqNorm z)⁻¹) :=
    (DPoly2.tt h1).inv h1 (fun z hz => by
      have hs := sqNorm_nonneg' z
      rw [abs_of_nonneg hs]; linarith)
  refine DPoly2.congr (φ := fun z => 1 + (-2) * (sqNorm z)⁻¹) (fun z hz => ?_)
    ((DPoly2.const T 1).add h1 ((DPoly2.const T (-2)).mul h1 hinv))
  unfold Vfun; ring

theorem DPoly2.vinv {T : ℝ} (hT : 3 ≤ T) : DPoly2 T (fun z => (Vfun z)⁻¹) := by
  have h1 : (1:ℝ) ≤ T := by linarith
  have hinv : DPoly2 T (fun z => (sqNorm z + (-2))⁻¹) :=
    ((DPoly2.tt h1).add h1 (DPoly2.const T (-2))).inv h1 (fun z hz => by
      have hs := sqNorm_nonneg' z
      rw [abs_of_nonneg (by linarith)]; linarith)
  refine DPoly2.congr (φ := fun z => sqNorm z * (sqNorm z + (-2))⁻¹) (fun z hz => ?_)
    ((DPoly2.tt h1).mul h1 hinv)
  have : 0 < sqNorm z := by linarith
  have hne : sqNorm z - 2 ≠ 0 := by linarith
  have hne2 : sqNorm z + (-2) ≠ 0 := by linarith
  unfold Vfun; field_simp; ring

theorem DPoly2.sf {T : ℝ} (hT : 3 ≤ T) (k : Fin 4) : DPoly2 T (fun z => sfun k z) := by
  unfold sfun
  by_cases hk : k = 3
  · simp only [hk, ite_true]; exact DPoly2.vinv hT
  · simp only [hk, ite_false]; exact DPoly2.vv hT

theorem DPoly2.sum4 {T : ℝ} (hT : 1 ≤ T) {φ : Fin 4 → C2 → ℝ} (h : ∀ k, DPoly2 T (φ k)) :
    DPoly2 T (fun z => ∑ k : Fin 4, φ k z) := by
  simp only [Fin.sum_univ_four]
  exact (((h 0).add hT (h 1)).add hT (h 2)).add hT (h 3)

theorem DPoly2.gtn {T : ℝ} (hT : 3 ≤ T) (a b : Fin 4) : DPoly2 T (fun z => GTN z a b) := by
  have h1 : (1:ℝ) ≤ T := by linarith
  refine DPoly2.congr (φ := fun z => ∑ k : Fin 4, Tent k a z * sfun k z * Tent k b z) (fun z hz => ?_) ?_
  · exact (GTN_eq_sum z (by linarith) a b).symm
  · exact DPoly2.sum4 h1 fun k => ((DPoly2.tent hT k a).mul h1 (DPoly2.sf hT k)).mul h1 (DPoly2.tent hT k b)

end EinsteinSmallDiameter.Construction.AHEndAux
