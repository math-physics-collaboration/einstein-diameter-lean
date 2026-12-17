import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxDPoly
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxLapForm


/-!
# Explicit polynomial bounds for the Taub–NUT model and its inverse (helper for `coordLap_close`)

`jacTm z k a = Tent k a z` (explicit coframe entries), `GTN = Tᵀ diag(s) T`, `GTN⁻¹ = Tᵀ diag(w) T`, hence
`GTN` entries are `DPoly` and `GTN⁻¹` entries are polynomially bounded on `t > T ≥ 3`.
-/

open scoped ContDiff ComplexConjugate Matrix

namespace EinsteinSmallDiameter.Construction.AHEndAux
open EinsteinSmallDiameter.Construction AHEndModel

/-- Index table of the coframe matrix `jacTm`. -/
def idxT : Fin 4 → Fin 4 → Fin 4 := ![![2, 3, 0, 1], ![3, 2, 1, 0], ![0, 1, 2, 3], ![1, 0, 3, 2]]
/-- Sign table of the coframe matrix `jacTm`. -/
def sgnT : Fin 4 → Fin 4 → ℝ := ![![1, 1, 1, 1], ![1, -1, -1, 1], ![1, 1, -1, -1], ![-1, 1, -1, 1]]

/-- Entry `(k, a)` of the coframe matrix, as an explicit function of `z`. -/
noncomputable def Tent (k a : Fin 4) (z : C2) : ℝ :=
  (if k = 3 then 4 * (sqNorm z)⁻¹ else 2) * sgnT k a * ucoord (idxT k a) z

theorem jacTm_eq_Tent (z : C2) (hz : 0 < sqNorm z) (k a : Fin 4) : jacTm z k a = Tent k a z := by
  have hs := sqNorm_eq z
  have hs' : sqNorm z ≠ 0 := hz.ne'
  rw [jacTm_eq]
  fin_cases k <;> fin_cases a <;>
  simp [jacTx, Tent, idxT, sgnT, ucoord, ← hs] <;> field_simp

/-- The diagonal weights `V, V, V, V⁻¹`. -/
noncomputable def sfun (k : Fin 4) (z : C2) : ℝ := if k = 3 then (Vfun z)⁻¹ else Vfun z

theorem GTN_eq_sum (z : C2) (hz : 0 < sqNorm z) (a b : Fin 4) :
    GTN z a b = ∑ k : Fin 4, Tent k a z * sfun k z * Tent k b z := by
  have h := congrFun (congrFun (gTN_eq_TLT z) a) b
  simp only [Matrix.of_apply] at h
  unfold GTN
  rw [h]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_four, sfun]
  simp [jacTm_eq_Tent z hz]

theorem DPoly.tent {T : ℝ} (hT : 3 ≤ T) (k a : Fin 4) : DPoly T (fun z => Tent k a z) := by
  have h1 : (1:ℝ) ≤ T := by linarith
  unfold Tent
  by_cases hk : k = 3
  · simp only [hk, ite_true]
    have hinv : DPoly T (fun z => (sqNorm z)⁻¹) :=
      (DPoly.tt h1).inv (fun z hz => by
        have hs := sqNorm_nonneg' z
        rw [abs_of_nonneg hs]; linarith)
    exact (((DPoly.const T 4).mul h1 hinv).mul h1 (DPoly.const T _)).mul h1 (DPoly.coord h1 _)
  · simp only [hk, ite_false]
    exact (((DPoly.const T 2).mul h1 (DPoly.const T _)).mul h1 (DPoly.coord h1 _))

theorem DPoly.vv {T : ℝ} (hT : 3 ≤ T) : DPoly T (fun z => Vfun z) := by
  have h1 : (1:ℝ) ≤ T := by linarith
  have hinv : DPoly T (fun z => (sqNorm z)⁻¹) :=
    (DPoly.tt h1).inv (fun z hz => by
      have hs := sqNorm_nonneg' z
      rw [abs_of_nonneg hs]; linarith)
  refine DPoly.congr (φ := fun z => 1 + (-2) * (sqNorm z)⁻¹) (fun z hz => ?_)
    ((DPoly.const T 1).add h1 ((DPoly.const T (-2)).mul h1 hinv))
  unfold Vfun; ring

theorem DPoly.vinv {T : ℝ} (hT : 3 ≤ T) : DPoly T (fun z => (Vfun z)⁻¹) := by
  have h1 : (1:ℝ) ≤ T := by linarith
  have hinv : DPoly T (fun z => (sqNorm z + (-2))⁻¹) :=
    ((DPoly.tt h1).add h1 (DPoly.const T (-2))).inv (fun z hz => by
      have hs := sqNorm_nonneg' z
      rw [abs_of_nonneg (by linarith)]; linarith)
  refine DPoly.congr (φ := fun z => sqNorm z * (sqNorm z + (-2))⁻¹) (fun z hz => ?_)
    ((DPoly.tt h1).mul h1 hinv)
  have : 0 < sqNorm z := by linarith
  have hne : sqNorm z - 2 ≠ 0 := by linarith
  have hne2 : sqNorm z + (-2) ≠ 0 := by linarith
  unfold Vfun; field_simp; ring

theorem DPoly.sf {T : ℝ} (hT : 3 ≤ T) (k : Fin 4) : DPoly T (fun z => sfun k z) := by
  unfold sfun
  by_cases hk : k = 3
  · simp only [hk, ite_true]; exact DPoly.vinv hT
  · simp only [hk, ite_false]; exact DPoly.vv hT

theorem DPoly.sum4 {T : ℝ} (hT : 1 ≤ T) {φ : Fin 4 → C2 → ℝ} (h : ∀ k, DPoly T (φ k)) :
    DPoly T (fun z => ∑ k : Fin 4, φ k z) := by
  simp only [Fin.sum_univ_four]
  exact (((h 0).add hT (h 1)).add hT (h 2)).add hT (h 3)

theorem DPoly.gtn {T : ℝ} (hT : 3 ≤ T) (a b : Fin 4) : DPoly T (fun z => GTN z a b) := by
  have h1 : (1:ℝ) ≤ T := by linarith
  refine DPoly.congr (φ := fun z => ∑ k : Fin 4, Tent k a z * sfun k z * Tent k b z) (fun z hz => ?_) ?_
  · exact (GTN_eq_sum z (by linarith) a b).symm
  · exact DPoly.sum4 h1 fun k => ((DPoly.tent hT k a).mul h1 (DPoly.sf hT k)).mul h1 (DPoly.tent hT k b)

/-- Weights of the inverse: `1/(Λ_k² s_k)`. -/
noncomputable def wfun (k : Fin 4) (z : C2) : ℝ :=
  if k = 3 then (sqNorm z) ^ 2 * Vfun z / 256 else (16 * (sqNorm z) ^ 2 * Vfun z)⁻¹

theorem GTN_inv_eq (z : C2) (hz : 2 < sqNorm z) (a b : Fin 4) :
    (Matrix.of (GTN z))⁻¹ a b = ∑ k : Fin 4, Tent k a z * wfun k z * Tent k b z := by
  have h0 : 0 < sqNorm z := by linarith
  have hV : Vfun z = (sqNorm z - 2) / sqNorm z := by unfold Vfun; field_simp
  have hne : sqNorm z - 2 ≠ 0 := by linarith
  have hVpos : 0 < Vfun z := by rw [hV]; exact div_pos (by linarith) h0
  have hs := sqNorm_eq z
  set Tm := jacTm z with hTm
  have hTT : Tm * Tmᵀ = Matrix.diagonal ![4 * sqNorm z, 4 * sqNorm z, 4 * sqNorm z, 16 / sqNorm z] := by
    rw [hTm, jacTm_eq, jacTx_mul_transpose _ _ _ _ (by rw [← hs]; exact h0), ← hs]
  have hG : Matrix.of (GTN z) = Tmᵀ * Matrix.diagonal ![Vfun z, Vfun z, Vfun z, (Vfun z)⁻¹] * Tm :=
    gTN_eq_TLT z
  set wv : Fin 4 → ℝ := fun k => wfun k z with hwv
  have hdiag : Matrix.diagonal ![Vfun z, Vfun z, Vfun z, (Vfun z)⁻¹] *
      Matrix.diagonal ![4 * sqNorm z, 4 * sqNorm z, 4 * sqNorm z, 16 / sqNorm z] * Matrix.diagonal wv =
      Matrix.diagonal ![(4 * sqNorm z)⁻¹, (4 * sqNorm z)⁻¹, (4 * sqNorm z)⁻¹, (16 / sqNorm z)⁻¹] := by
    simp only [Matrix.diagonal_mul_diagonal]
    congr 1
    funext k
    fin_cases k <;> simp [hwv, wfun] <;> field_simp <;> norm_num
  have hL : Tmᵀ * Matrix.diagonal ![(4 * sqNorm z)⁻¹, (4 * sqNorm z)⁻¹, (4 * sqNorm z)⁻¹, (16 / sqNorm z)⁻¹] *
      Tm = 1 := by
    have h1 : Tm * (Tmᵀ * Matrix.diagonal ![(4 * sqNorm z)⁻¹, (4 * sqNorm z)⁻¹, (4 * sqNorm z)⁻¹,
        (16 / sqNorm z)⁻¹]) = 1 := by
      rw [← Matrix.mul_assoc, hTT, Matrix.diagonal_mul_diagonal]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h0.ne'] <;> try field_simp
    rw [Matrix.mul_assoc]
    have := mul_eq_one_comm.1 h1
    rw [← Matrix.mul_assoc]; exact this
  have hM : Matrix.of (GTN z) * (Tmᵀ * Matrix.diagonal wv * Tm) = 1 := by
    rw [hG]
    calc Tmᵀ * Matrix.diagonal ![Vfun z, Vfun z, Vfun z, (Vfun z)⁻¹] * Tm * (Tmᵀ * Matrix.diagonal wv * Tm)
        = Tmᵀ * Matrix.diagonal ![Vfun z, Vfun z, Vfun z, (Vfun z)⁻¹] * (Tm * Tmᵀ) * Matrix.diagonal wv * Tm := by
          simp only [Matrix.mul_assoc]
      _ = Tmᵀ * (Matrix.diagonal ![Vfun z, Vfun z, Vfun z, (Vfun z)⁻¹] *
          Matrix.diagonal ![4 * sqNorm z, 4 * sqNorm z, 4 * sqNorm z, 16 / sqNorm z] * Matrix.diagonal wv) * Tm := by
          rw [hTT]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hdiag]; exact hL
  rw [Matrix.inv_eq_right_inv hM]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_four, hwv]
  simp [hTm, jacTm_eq_Tent z h0]

theorem PolyB.wf {T : ℝ} (hT : 3 ≤ T) (k : Fin 4) : PolyB T (fun z => wfun k z) := by
  unfold wfun
  by_cases hk : k = 3
  · simp only [hk, ite_true]
    refine ⟨1, 2, fun z hz => ?_⟩
    have h0 : 0 < sqNorm z := by linarith
    have hV : Vfun z = (sqNorm z - 2) / sqNorm z := by unfold Vfun; field_simp
    have hV0 : 0 < Vfun z := by rw [hV]; exact div_pos (by linarith) h0
    have hV1 : Vfun z ≤ 1 := by unfold Vfun; have : 0 ≤ 2 / sqNorm z := by positivity
                                linarith
    rw [abs_of_nonneg (by positivity)]
    have : sqNorm z ^ 2 * Vfun z / 256 ≤ sqNorm z ^ 2 := by
      have : sqNorm z ^ 2 * Vfun z ≤ sqNorm z ^ 2 := by nlinarith [sq_nonneg (sqNorm z)]
      have h3 : 0 ≤ sqNorm z ^ 2 * Vfun z := by positivity
      linarith
    nlinarith [sq_nonneg (sqNorm z)]
  · simp only [hk, ite_false]
    refine ⟨1, 0, fun z hz => ?_⟩
    have h0 : 0 < sqNorm z := by linarith
    have hV : Vfun z = (sqNorm z - 2) / sqNorm z := by unfold Vfun; field_simp
    have hge : 1 ≤ 16 * sqNorm z ^ 2 * Vfun z := by
      rw [hV]
      have : 16 * sqNorm z ^ 2 * ((sqNorm z - 2) / sqNorm z) = 16 * sqNorm z * (sqNorm z - 2) := by
        field_simp
      rw [this]; nlinarith
    simp only [pow_zero, mul_one]
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ hge

theorem PolyB.tent {T : ℝ} (hT : 3 ≤ T) (k a : Fin 4) : PolyB T (fun z => Tent k a z) :=
  (DPoly.tent hT k a).poly

theorem PolyB.ginv {T : ℝ} (hT : 3 ≤ T) (a b : Fin 4) :
    PolyB T (fun z => (Matrix.of (GTN z))⁻¹ a b) := by
  have h1 : (1:ℝ) ≤ T := by linarith
  refine PolyB.congr (φ := fun z => ∑ k : Fin 4, Tent k a z * wfun k z * Tent k b z) (fun z hz => ?_) ?_
  · exact (GTN_inv_eq z (by linarith) a b).symm
  · exact PolyB.sum h1 _ fun k _ => ((PolyB.tent hT k a).mul (PolyB.wf hT k)).mul (PolyB.tent hT k b)

end EinsteinSmallDiameter.Construction.AHEndAux
