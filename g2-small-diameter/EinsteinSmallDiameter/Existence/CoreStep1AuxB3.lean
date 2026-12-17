import EinsteinSmallDiameter.Existence.CoreStep1AuxB2
import EinsteinSmallDiameter.Existence.SpacesLeavesAux

/-!
# Cartan steps and `x`-derivatives for `codiff1_d_eq_neg_prodLaplacian` (helper of `CoreStep1.lean`)

`cartan3` (`ι_{X₂}ι_{X₁}ι_{X₀} dκ` in terms of `∂ⱼ` of contractions and `d ι³κ`), `mfderiv_slx`,
`dfF`, `kap = ∗_N df` (`C¹`, `kap_smooth`), the frame evaluations `kap_X12/X02/X01` and
`term_12/02/01` (the `∂ⱼ` terms are `∓∂ⱼ²f`).
-/

open scoped ContDiff Manifold Topology InnerProductSpace
open Set Bundle
namespace EinsteinSmallDiameter
namespace Existence
namespace CoreStep1AuxB
open Construction CoreProduct CoreFrame
local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)
variable (Y : CoreY)

/-- Cartan three times: `T(X₀,X₁,X₂,v) = ∂₀κ(X₁,X₂,v) − ∂₁κ(X₀,X₂,v) + ∂₂κ(X₀,X₁,v) − dκ(X₀,X₁,X₂,v)`,
for a `C¹` form `κ`; `∂ⱼκ(…,v) = ∂ⱼ(κ(…,v))`. Stated with `contractX`. -/
theorem cartan3 {k : ℕ} {κ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (k + 3)}
    (hκ : TauCeti.IsSmoothForm 𝓘₇ 1 κ) (q : E3 × Y.ah.Y) :
    atPoint (contractX Y 2 (contractX Y 1 (contractX Y 0 (TauCeti.mextDeriv κ)))) q =
      xDeriv Y 0 (contractX Y 2 (contractX Y 1 κ)) q - xDeriv Y 1 (contractX Y 2 (contractX Y 0 κ)) q
        + xDeriv Y 2 (contractX Y 1 (contractX Y 0 κ)) q
        - atPoint (TauCeti.mextDeriv (contractX Y 2 (contractX Y 1 (contractX Y 0 κ)))) q := by
  have h0 := isSmoothForm_contractX Y hκ 0
  have h01 := isSmoothForm_contractX Y h0 1
  have h1 := isSmoothForm_contractX Y hκ 1
  have lin : ∀ (m : ℕ) (i : Fin 3) (a b : Alt (m + 1)),
      (a - b).curryLeft (Xv i) = a.curryLeft (Xv i) - b.curryLeft (Xv i) :=
    fun m i a b => map_sub (contrCLM m i) a b
  have A0 : (atPoint (TauCeti.mextDeriv κ) q).curryLeft (Xv 0) =
      xDeriv Y 0 κ q - atPoint (TauCeti.mextDeriv (contractX Y 0 κ)) q :=
    contractX_mextDeriv1 Y hκ 0 q
  have A1 : (atPoint (TauCeti.mextDeriv (contractX Y 0 κ)) q).curryLeft (Xv 1) =
      xDeriv Y 1 (contractX Y 0 κ) q - atPoint (TauCeti.mextDeriv (contractX Y 1 (contractX Y 0 κ))) q :=
    contractX_mextDeriv1 Y h0 1 q
  have A2 : (atPoint (TauCeti.mextDeriv (contractX Y 1 (contractX Y 0 κ))) q).curryLeft (Xv 2) =
      xDeriv Y 2 (contractX Y 1 (contractX Y 0 κ)) q -
        atPoint (TauCeti.mextDeriv (contractX Y 2 (contractX Y 1 (contractX Y 0 κ)))) q :=
    contractX_mextDeriv1 Y h01 2 q
  have B1 := xDeriv_contractX Y hκ 1 0 q
  have B2 := xDeriv_contractX Y h1 2 0 q
  have B3 := xDeriv_contractX Y h0 2 1 q
  change (((atPoint (TauCeti.mextDeriv κ) q).curryLeft (Xv 0)).curryLeft (Xv 1)).curryLeft (Xv 2) = _
  rw [A0]
  simp only [lin]
  rw [A1]
  simp only [lin]
  rw [A2, ← B1, ← B2, ← B3]
  abel

/-- The derivative of the slice `x ↦ (x, y)` is `u ↦ e37 (u, 0)`. -/
theorem mfderiv_slx (y : Y.ah.Y) (x : E3) (u : E3) :
    mfderiv 𝓘(ℝ, E3) 𝓘₇ (fun x' : E3 => (x', y)) x u = e37 (u, 0) := by
  have hc : ContinuousAt (fun x' : E3 => (x', y)) x := (contMDiff_slx_aux Y y).continuous.continuousAt
  have h : HasMFDerivAt 𝓘(ℝ, E3) 𝓘₇ (fun x' : E3 => (x', y)) x
      ((e37 : E3 × E4 →L[ℝ] E7).comp (ContinuousLinearMap.inl ℝ E3 E4)) := by
    refine ⟨hc, ?_⟩
    have hw : ∀ z : E3, writtenInExtChartAt 𝓘(ℝ, E3) 𝓘₇ x (fun x' : E3 => (x', y)) z =
        e37 (z, chartAt E4 y y) := by
      intro z
      simp only [writtenInExtChartAt, Function.comp]
      rw [extChartAt_cp Y (x, y)]
      simp [extChartAt_model_space_eq_id]
    rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ]
    have hg : HasFDerivAt (fun z : E3 => e37 (z, chartAt E4 y y))
        ((e37 : E3 × E4 →L[ℝ] E7).comp (ContinuousLinearMap.inl ℝ E3 E4)) (extChartAt 𝓘(ℝ, E3) x x) := by
      have h1 : HasFDerivAt (fun z : E3 => ((z, chartAt E4 y y) : E3 × E4)) (ContinuousLinearMap.inl ℝ E3 E4)
          (extChartAt 𝓘(ℝ, E3) x x) :=
        (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
      exact (e37 : E3 × E4 →L[ℝ] E7).hasFDerivAt.comp _ h1
    have hfun : writtenInExtChartAt 𝓘(ℝ, E3) 𝓘₇ x (fun x' : E3 => (x', y)) =
        fun z : E3 => e37 (z, chartAt E4 y y) := funext hw
    rw [hfun]
    exact hg
  rw [h.mfderiv]
  rfl

/-- `df` as a rough 1-form. -/
noncomputable def dfF (f : E3 × Y.ah.Y → ℝ) : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 1 :=
  TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘₇ f)

theorem dfF_Xv {f : E3 × Y.ah.Y → ℝ} (hf : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ f) (q : E3 × Y.ah.Y) (i : Fin 3) :
    dfF Y f q ![Xv i] = fderiv ℝ (fun x' : E3 => f (x', q.2)) q.1 (EuclideanSpace.single i 1) := by
  unfold dfF
  refine (TauCeti.mextDeriv_ofFunction_apply (I := 𝓘₇) f q (Xv i)).trans ?_
  have hs := contMDiff_slx_aux Y q.2
  have hcomp : mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun x' : E3 => f (x', q.2)) q.1 =
      (mfderiv 𝓘₇ 𝓘(ℝ, ℝ) f (q.1, q.2)).comp (mfderiv 𝓘(ℝ, E3) 𝓘₇ (fun x' : E3 => (x', q.2)) q.1) :=
    mfderiv_comp q.1 (hf.mdifferentiable (by simp) _) ((hs.mdifferentiable (by simp)) _)
  have h2 : mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun x' : E3 => f (x', q.2)) q.1 (EuclideanSpace.single i 1) =
      mfderiv 𝓘₇ 𝓘(ℝ, ℝ) f q (Xv i) := by
    rw [hcomp]
    exact congrArg (fun w => mfderiv 𝓘₇ 𝓘(ℝ, ℝ) f (q.1, q.2) w) (mfderiv_slx Y q.2 q.1 _)
  rw [mfderiv_eq_fderiv] at h2
  exact h2.symm

theorem hasDerivAt_dfF {f : E3 × Y.ah.Y → ℝ} (hf : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ f) (q : E3 × Y.ah.Y)
    (j : Fin 3) :
    HasDerivAt (fun t : ℝ => dfF Y f (q.1 + t • EuclideanSpace.single j 1, q.2) ![Xv j])
      (iteratedFDeriv ℝ 2 (fun x' : E3 => f (x', q.2)) q.1
        ![EuclideanSpace.single j 1, EuclideanSpace.single j 1]) 0 := by
  have hh : ContDiff ℝ 2 (fun x' : E3 => f (x', q.2)) := contDiff_slice_x Y hf q.2
  have hd1 : ContDiff ℝ 1 (fderiv ℝ (fun x' : E3 => f (x', q.2))) := hh.fderiv_right (by norm_num)
  have hda : DifferentiableAt ℝ (fderiv ℝ (fun x' : E3 => f (x', q.2))) q.1 :=
    (hd1.differentiable (by norm_num)) _
  have hline : HasDerivAt (fun t : ℝ => q.1 + t • (EuclideanSpace.single j 1 : E3))
      (EuclideanSpace.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (EuclideanSpace.single j 1 : E3)).const_add q.1
  have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ (fun x' : E3 => f (x', q.2)) (q.1 + t • EuclideanSpace.single j 1))
      (fderiv ℝ (fderiv ℝ (fun x' : E3 => f (x', q.2))) q.1 (EuclideanSpace.single j 1)) 0 := by
    have hda' : HasFDerivAt (fderiv ℝ (fun x' : E3 => f (x', q.2)))
        (fderiv ℝ (fderiv ℝ (fun x' : E3 => f (x', q.2))) q.1) (q.1 + (0:ℝ) • (EuclideanSpace.single j 1 : E3)) := by
      simpa using hda.hasFDerivAt
    exact hda'.comp_hasDerivAt (0:ℝ) hline
  have h2 := h1.clm_apply (hasDerivAt_const (0:ℝ) (EuclideanSpace.single j 1 : E3))
  have hfun : (fun t : ℝ => dfF Y f (q.1 + t • EuclideanSpace.single j 1, q.2) ![Xv j]) =
      fun t : ℝ => fderiv ℝ (fun x' : E3 => f (x', q.2)) (q.1 + t • EuclideanSpace.single j 1)
        (EuclideanSpace.single j 1) := by
    funext t
    exact dfF_Xv Y hf (q.1 + t • EuclideanSpace.single j 1, q.2) j
  rw [hfun, iteratedFDeriv_two_apply]
  simpa using h2

/-- `∗_N df`. -/
noncomputable def kap (f : E3 × Y.ah.Y → ℝ) : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 6 :=
  fun q => starφ (phiN Y q) one_add_six (dfF Y f q)

/-- the four vectors `ιF₀,…,ιF₃`. -/
noncomputable def vF (p : E3 × Y.ah.Y) : Fin 4 → E7 := fun c => Ef Y p (c.succ.succ.succ)

/-- evaluation at a tuple as a continuous linear map. -/
noncomputable def evalCLM (k : ℕ) (v : Fin k → E7) : Alt k →L[ℝ] ℝ :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E7) ℝ v).comp
    (ContinuousAlternatingMap.toContinuousMultilinearMapLI (𝕜 := ℝ) (E := E7) (F := ℝ) (ι := Fin k)).toContinuousLinearMap

theorem evalCLM_apply (k : ℕ) (v : Fin k → E7) (a : Alt k) : evalCLM k v a = a v := rfl

theorem hasDerivAt_xDeriv_eval {k : ℕ} {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k}
    (hζ : TauCeti.IsSmoothForm 𝓘₇ 1 ζ) (j : Fin 3) (q : E3 × Y.ah.Y) (v : Fin k → E7) :
    HasDerivAt (fun t : ℝ => atPoint ζ (q.1 + t • EuclideanSpace.single j 1, q.2) v)
      (xDeriv Y j ζ q v) 0 := by
  have hd := (differentiableAt_line Y hζ j q).hasDerivAt
  have h2 := (evalCLM k v).hasFDerivAt.comp_hasDerivAt (0:ℝ) hd
  exact h2

theorem xDeriv_eval_eq {k : ℕ} {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k}
    (hζ : TauCeti.IsSmoothForm 𝓘₇ 1 ζ) (j : Fin 3) (q : E3 × Y.ah.Y) (v : Fin k → E7) (c : ℝ)
    (h : HasDerivAt (fun t : ℝ => atPoint ζ (q.1 + t • EuclideanSpace.single j 1, q.2) v) c 0) :
    xDeriv Y j ζ q v = c :=
  (hasDerivAt_xDeriv_eval Y hζ j q v).unique h

theorem kap_X12 (f : E3 × Y.ah.Y → ℝ) (p : E3 × Y.ah.Y) :
    atPoint (contractX Y 2 (contractX Y 1 (kap Y f))) p (vF Y p) = -dfF Y f p ![Xv 0] := by
  have h := starV_X12 Y p (dfF Y f p)
  have e : (Matrix.vecCons (Xv 1) (Matrix.vecCons (Xv 2) (vF Y p)) : Fin 6 → E7) =
      ![Ef Y p 1, Ef Y p 2, Ef Y p 3, Ef Y p 4, Ef Y p 5, Ef Y p 6] := by
    funext i; fin_cases i <;> rfl
  have e2 : atPoint (contractX Y 2 (contractX Y 1 (kap Y f))) p (vF Y p) =
      starφ (phiN Y p) one_add_six (dfF Y f p) (Matrix.vecCons (Xv 1) (Matrix.vecCons (Xv 2) (vF Y p))) := rfl
  rw [e2, e]
  exact h

theorem kap_X02 (f : E3 × Y.ah.Y → ℝ) (p : E3 × Y.ah.Y) :
    atPoint (contractX Y 2 (contractX Y 0 (kap Y f))) p (vF Y p) = dfF Y f p ![Xv 1] := by
  have h := starV_X02 Y p (dfF Y f p)
  have e : (Matrix.vecCons (Xv 0) (Matrix.vecCons (Xv 2) (vF Y p)) : Fin 6 → E7) =
      ![Ef Y p 0, Ef Y p 2, Ef Y p 3, Ef Y p 4, Ef Y p 5, Ef Y p 6] := by
    funext i; fin_cases i <;> rfl
  have e2 : atPoint (contractX Y 2 (contractX Y 0 (kap Y f))) p (vF Y p) =
      starφ (phiN Y p) one_add_six (dfF Y f p) (Matrix.vecCons (Xv 0) (Matrix.vecCons (Xv 2) (vF Y p))) := rfl
  rw [e2, e]
  exact h

theorem kap_X01 (f : E3 × Y.ah.Y → ℝ) (p : E3 × Y.ah.Y) :
    atPoint (contractX Y 1 (contractX Y 0 (kap Y f))) p (vF Y p) = -dfF Y f p ![Xv 2] := by
  have h := starV_X01 Y p (dfF Y f p)
  have e : (Matrix.vecCons (Xv 0) (Matrix.vecCons (Xv 1) (vF Y p)) : Fin 6 → E7) =
      ![Ef Y p 0, Ef Y p 1, Ef Y p 3, Ef Y p 4, Ef Y p 5, Ef Y p 6] := by
    funext i; fin_cases i <;> rfl
  have e2 : atPoint (contractX Y 1 (contractX Y 0 (kap Y f))) p (vF Y p) =
      starφ (phiN Y p) one_add_six (dfF Y f p) (Matrix.vecCons (Xv 0) (Matrix.vecCons (Xv 1) (vF Y p))) := rfl
  rw [e2, e]
  exact h

theorem dfF_smooth {f : E3 × Y.ah.Y → ℝ} (hf : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ f) :
    TauCeti.IsSmoothForm 𝓘₇ 1 (dfF Y f) := by
  have h : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.RoughForm.ofFunction 𝓘₇ f) :=
    TauCeti.isSmoothForm_ofFunction_iff.2 hf
  exact TauCeti.isSmoothForm_mextDeriv h (n := 1) (by simp)

theorem kap_smooth {f : E3 × Y.ah.Y → ℝ} (hf : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ f) :
    TauCeti.IsSmoothForm 𝓘₇ 1 (kap Y f) :=
  slv_isSmoothForm_natural (fun w β => starφ w one_add_six β) (slv_contDiffOn_starφ one_add_six)
    (slv_nat_starφ one_add_six) (phiN Y) (CoreStep1Aux.phiN_smooth' Y |>.of_le (by simp))
    (phiN_positive Y) (dfF Y f) (dfF_smooth Y hf)

/-- `∂ⱼ²` of the `x`-slice. -/
noncomputable def D2 (f : E3 × Y.ah.Y → ℝ) (j : Fin 3) (q : E3 × Y.ah.Y) : ℝ :=
  iteratedFDeriv ℝ 2 (fun x' : E3 => f (x', q.2)) q.1
    ![EuclideanSpace.single j 1, EuclideanSpace.single j 1]

theorem term_12 {f : E3 × Y.ah.Y → ℝ} (hf : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ f) (q : E3 × Y.ah.Y) :
    xDeriv Y 0 (contractX Y 2 (contractX Y 1 (kap Y f))) q (vF Y q) = -D2 Y f 0 q := by
  have hs := isSmoothForm_contractX Y (isSmoothForm_contractX Y (kap_smooth Y hf) 1) 2
  refine xDeriv_eval_eq Y hs 0 q _ _ ?_
  have h := (hasDerivAt_dfF Y hf q 0).neg
  have hfun : (fun t : ℝ => atPoint (contractX Y 2 (contractX Y 1 (kap Y f)))
      (q.1 + t • EuclideanSpace.single 0 1, q.2) (vF Y q)) =
      fun t : ℝ => -dfF Y f (q.1 + t • EuclideanSpace.single 0 1, q.2) ![Xv 0] := by
    funext t
    exact kap_X12 Y f (q.1 + t • EuclideanSpace.single 0 1, q.2)
  rw [hfun]
  exact h

theorem term_02 {f : E3 × Y.ah.Y → ℝ} (hf : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ f) (q : E3 × Y.ah.Y) :
    xDeriv Y 1 (contractX Y 2 (contractX Y 0 (kap Y f))) q (vF Y q) = D2 Y f 1 q := by
  have hs := isSmoothForm_contractX Y (isSmoothForm_contractX Y (kap_smooth Y hf) 0) 2
  refine xDeriv_eval_eq Y hs 1 q _ _ ?_
  have h := (hasDerivAt_dfF Y hf q 1)
  have hfun : (fun t : ℝ => atPoint (contractX Y 2 (contractX Y 0 (kap Y f)))
      (q.1 + t • EuclideanSpace.single 1 1, q.2) (vF Y q)) =
      fun t : ℝ => dfF Y f (q.1 + t • EuclideanSpace.single 1 1, q.2) ![Xv 1] := by
    funext t
    exact kap_X02 Y f (q.1 + t • EuclideanSpace.single 1 1, q.2)
  rw [hfun]
  exact h

theorem term_01 {f : E3 × Y.ah.Y → ℝ} (hf : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ f) (q : E3 × Y.ah.Y) :
    xDeriv Y 2 (contractX Y 1 (contractX Y 0 (kap Y f))) q (vF Y q) = -D2 Y f 2 q := by
  have hs := isSmoothForm_contractX Y (isSmoothForm_contractX Y (kap_smooth Y hf) 0) 1
  refine xDeriv_eval_eq Y hs 2 q _ _ ?_
  have h := (hasDerivAt_dfF Y hf q 2).neg
  have hfun : (fun t : ℝ => atPoint (contractX Y 1 (contractX Y 0 (kap Y f)))
      (q.1 + t • EuclideanSpace.single 2 1, q.2) (vF Y q)) =
      fun t : ℝ => -dfF Y f (q.1 + t • EuclideanSpace.single 2 1, q.2) ![Xv 2] := by
    funext t
    exact kap_X01 Y f (q.1 + t • EuclideanSpace.single 2 1, q.2)
  rw [hfun]
  exact h

end CoreStep1AuxB
end Existence
end EinsteinSmallDiameter
