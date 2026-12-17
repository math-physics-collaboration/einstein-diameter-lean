import EinsteinSmallDiameter.AHBuild.StereoAux1

open scoped ContDiff Matrix
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Construction.AHEndModel

namespace EinsteinSmallDiameter.AHBuild

theorem contDiff_entry (i j : Fin 3) : ContDiff ℝ ∞ (fun S : M3 => S i j) :=
  contDiff_pi.1 (contDiff_pi.1 contDiff_id i) j

theorem contDiff_mtr_mmul (B : M3) : ContDiff ℝ ∞ (fun S : M3 => mtr (mmul S B)) := by
  simp only [mtr, mmul]
  refine ContDiff.sum fun i _ => ContDiff.sum fun k _ => ?_
  exact (contDiff_entry i k).mul contDiff_const

theorem contDiff_Sinv : ContDiff ℝ ∞ Sinv := by
  refine contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_
  have h : (fun y : E4 => Sinv y i j) = fun y =>
      (‖y‖ ^ 2 + 1)⁻¹ * (2 * ∑ a, ycoord a y * ebas a i j + (‖y‖ ^ 2 - 1) * pole i j) :=
    funext fun y => Sinv_apply y i j
  rw [h]
  have hn : ContDiff ℝ ∞ (fun y : E4 => ‖y‖ ^ 2) := contDiff_norm_sq ℝ
  have hne : ∀ y : E4, ‖y‖ ^ 2 + 1 ≠ 0 := fun y => by positivity
  have hinv : ContDiff ℝ ∞ (fun y : E4 => (‖y‖ ^ 2 + 1)⁻¹) :=
    ContDiff.inv (hn.add (contDiff_const (c := (1 : ℝ)))) hne
  refine ContDiff.mul hinv ?_
  refine ContDiff.add (contDiff_const.mul (ContDiff.sum fun a _ => ?_)) ((hn.sub contDiff_const).mul contDiff_const)
  exact (ycoord a).contDiff.mul contDiff_const

theorem contDiffAt_stereo {S : M3} (hS : mtr (mmul S pole) ≠ 1) : ContDiffAt ℝ ∞ stereo S := by
  unfold stereo
  have : ContDiffAt ℝ ∞ (fun S : M3 => (WithLp.toLp 2 (fun a : Fin 4 =>
      mtr (mmul S (ebas a)) / (1 - mtr (mmul S pole))) : EuclideanSpace ℝ (Fin 4))) S := by
    refine contDiffAt_piLp' 2 fun a => ?_
    exact (contDiff_mtr_mmul _).contDiffAt.div (contDiff_const.sub (contDiff_mtr_mmul _)).contDiffAt
      (sub_ne_zero.2 (Ne.symm hS))
  exact this

theorem continuousAt_stereo {S : M3} (hS : mtr (mmul S pole) ≠ 1) : ContinuousAt stereo S :=
  (contDiffAt_stereo hS).continuousAt

theorem differentiable_Sinv : Differentiable ℝ Sinv := contDiff_Sinv.differentiable (by simp)

/-- The entry functional `S ↦ S i j`. -/
noncomputable def entryCLM (i j : Fin 3) : M3 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => Fin 3 → ℝ) i)

theorem entryCLM_apply (i j : Fin 3) (S : M3) : entryCLM i j S = S i j := rfl

theorem hasFDerivAt_Sinv_entry (y : E4) (i j : Fin 3) :
    HasFDerivAt (fun y => Sinv y i j) ((entryCLM i j).comp (fderiv ℝ Sinv y)) y :=
  (entryCLM i j).hasFDerivAt.comp y (differentiable_Sinv y).hasFDerivAt

theorem dSinv_entry (y v : E4) (i j : Fin 3) :
    fderiv ℝ Sinv y v i j = fderiv ℝ (fun y => Sinv y i j) y v := by
  rw [(hasFDerivAt_Sinv_entry y i j).fderiv]
  rfl

/-- A linear functional that is constant along `Sinv` kills `dSinv`. -/
theorem dSinv_of_const (ℓ : M3 →L[ℝ] ℝ) (c : ℝ) (h : ∀ y, ℓ (Sinv y) = c) (y v : E4) :
    ℓ (fderiv ℝ Sinv y v) = 0 := by
  have h1 : HasFDerivAt (fun y => ℓ (Sinv y)) (ℓ.comp (fderiv ℝ Sinv y)) y :=
    ℓ.hasFDerivAt.comp y (differentiable_Sinv y).hasFDerivAt
  have h2 : HasFDerivAt (fun y => ℓ (Sinv y)) (0 : E4 →L[ℝ] ℝ) y := by
    have : (fun y => ℓ (Sinv y)) = fun _ => c := funext h
    rw [this]; exact hasFDerivAt_const c y
  have := congrArg (fun L => L v) (h1.unique h2)
  simpa using this

theorem dSinv_symm (y v : E4) (i j : Fin 3) :
    fderiv ℝ Sinv y v i j = fderiv ℝ Sinv y v j i := by
  have := dSinv_of_const (entryCLM i j - entryCLM j i) 0
    (fun y => by simp [entryCLM_apply, Sinv_symm y i j]) y v
  simp only [ContinuousLinearMap.sub_apply, entryCLM_apply] at this
  linarith

theorem dSinv_trace (y v : E4) : mtr (fderiv ℝ Sinv y v) = 0 := by
  have := dSinv_of_const (entryCLM 0 0 + entryCLM 1 1 + entryCLM 2 2) 0
    (fun y => by
      have := Sinv_trace y
      simp only [mtr, Fin.sum_univ_three] at this
      simpa [entryCLM_apply] using this) y v
  simpa [mtr, Fin.sum_univ_three, entryCLM_apply] using this

theorem dSinv_tangent (y v : E4) : mtr (mmul (Sinv y) (fderiv ℝ Sinv y v)) = 0 := by
  have hd : ∀ i j, HasFDerivAt (fun y => Sinv y i j * Sinv y i j)
      (Sinv y i j • (entryCLM i j).comp (fderiv ℝ Sinv y) +
        Sinv y i j • (entryCLM i j).comp (fderiv ℝ Sinv y)) y :=
    fun i j => (hasFDerivAt_Sinv_entry y i j).mul (hasFDerivAt_Sinv_entry y i j)
  have hs : HasFDerivAt (fun y => ∑ i, ∑ j, Sinv y i j * Sinv y i j)
      (∑ i, ∑ j, (Sinv y i j • (entryCLM i j).comp (fderiv ℝ Sinv y) +
        Sinv y i j • (entryCLM i j).comp (fderiv ℝ Sinv y))) y :=
    HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => hd i j
  have h2 : HasFDerivAt (fun y => ∑ i, ∑ j, Sinv y i j * Sinv y i j) (0 : E4 →L[ℝ] ℝ) y := by
    have : (fun y => ∑ i, ∑ j, Sinv y i j * Sinv y i j) = fun _ => 1 := by
      funext y
      have := Sinv_frobenius y
      simpa [sq] using this
    rw [this]; exact hasFDerivAt_const 1 y
  have h3 := congrArg (fun L => L v) (hs.unique h2)
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, entryCLM_apply,
    ContinuousLinearMap.zero_apply, smul_eq_mul] at h3
  simp only [mtr, mmul]
  have h4 : ∑ i, ∑ k, Sinv y i k * fderiv ℝ Sinv y v k i =
      ∑ i, ∑ k, Sinv y i k * fderiv ℝ Sinv y v i k :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [dSinv_symm y v k i]
  rw [h4]
  have h5 : ∑ i, ∑ j, (Sinv y i j * fderiv ℝ Sinv y v i j + Sinv y i j * fderiv ℝ Sinv y v i j) =
      2 * ∑ i, ∑ k, Sinv y i k * fderiv ℝ Sinv y v i k := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  linarith

theorem fderiv_stereo_dSinv (y v : E4) :
    fderiv ℝ stereo (Sinv y) (fderiv ℝ Sinv y v) = v := by
  have hst : DifferentiableAt ℝ stereo (Sinv y) :=
    (contDiffAt_stereo (Sinv_mtr_pole_lt y).ne).differentiableAt (by simp)
  have h1 := hst.hasFDerivAt.comp y (differentiable_Sinv y).hasFDerivAt
  have : (stereo ∘ Sinv) = id := funext stereo_Sinv
  rw [this] at h1
  have := congrArg (fun L => L v) (h1.unique (hasFDerivAt_id y))
  simpa using this

theorem dSinv_injective (y : E4) : Function.Injective (fderiv ℝ Sinv y) := fun v w h => by
  rw [← fderiv_stereo_dSinv y v, ← fderiv_stereo_dSinv y w, h]

theorem dSinv_ne_zero (y : E4) {v : E4} (hv : v ≠ 0) : fderiv ℝ Sinv y v ≠ 0 := by
  intro h
  apply hv
  apply dSinv_injective y
  rw [h, map_zero]

theorem of_mmul (A B : M3) : Matrix.of (mmul A B) = Matrix.of A * Matrix.of B := by
  ext i j; simp [mmul, Matrix.mul_apply]

theorem mtr_eq_trace (A : M3) : mtr A = Matrix.trace (Matrix.of A) := by
  simp [mtr, Matrix.trace]

theorem of_mT (A : M3) : Matrix.of (mT A) = (Matrix.of A)ᵀ := by
  ext i j; rfl

theorem of_ofSO3 (A : SO3) : Matrix.of (ofSO3 A) = (A : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j; rfl

theorem so3_mul_transpose (A : SO3) :
    (A : Matrix (Fin 3) (Fin 3) ℝ) * (A : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff _ _).1 A.2.1

theorem so3_transpose_mul (A : SO3) :
    (A : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (A : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
  (Matrix.mem_orthogonalGroup_iff' _ _).1 A.2.1

theorem onS4_conj (A : SO3) {S : M3} (hS : OnS4 S) :
    OnS4 (mmul (mmul (ofSO3 A) S) (mT (ofSO3 A))) := by
  obtain ⟨hsym, htr, hn⟩ := hS
  have hM : (Matrix.of S)ᵀ = Matrix.of S := by
    ext i j; exact hsym j i
  have hc : Matrix.of (mmul (mmul (ofSO3 A) S) (mT (ofSO3 A))) =
      (A : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.of S * (A : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
    rw [of_mmul, of_mmul, of_mT, of_ofSO3]
  rw [mtr_eq_trace] at htr
  have hn' : Matrix.trace (Matrix.of S * Matrix.of S) = 1 := by
    rw [← of_mmul, ← mtr_eq_trace]; exact hn
  refine ⟨fun i j => ?_, ?_, ?_⟩
  · have h : (Matrix.of (mmul (mmul (ofSO3 A) S) (mT (ofSO3 A))))ᵀ =
        Matrix.of (mmul (mmul (ofSO3 A) S) (mT (ofSO3 A))) := by
      rw [hc, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hM, Matrix.mul_assoc]
    exact congrFun (congrFun h j) i
  · rw [mtr_eq_trace, hc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, so3_transpose_mul, Matrix.one_mul]
    exact htr
  · rw [mtr_eq_trace, of_mmul, hc]
    have : (A : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.of S * (A : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
        ((A : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.of S * (A : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) =
        (A : Matrix (Fin 3) (Fin 3) ℝ) * (Matrix.of S * Matrix.of S) * (A : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
      calc _ = (A : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.of S *
            ((A : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (A : Matrix (Fin 3) (Fin 3) ℝ)) * Matrix.of S *
            (A : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [so3_transpose_mul]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, so3_transpose_mul, Matrix.one_mul]
    exact hn'

theorem onS4_LamK1 {k1 : ℝ} (hk : k1 ^ 2 ≤ 4 / 3) : OnS4 (LamK1 k1) := by
  have hl : lamTop (k1 ^ 2) ^ 2 = 2 / 3 - (k1 ^ 2) / 2 := by
    unfold lamTop
    exact Real.sq_sqrt (by nlinarith)
  have ha : alphaC ^ 2 = 3 / 8 := by
    unfold alphaC
    exact Real.sq_sqrt (by norm_num)
  unfold LamK1
  refine ⟨fun i j => ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [mdiag]
  · simp only [mtr, Fin.sum_univ_three]
    simp [mdiag]
    ring
  · simp only [mtr, mmul, Fin.sum_univ_three]
    simp [mdiag]
    nlinarith [hl, ha]

end EinsteinSmallDiameter.AHBuild
