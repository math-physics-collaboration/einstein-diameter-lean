import EinsteinSmallDiameter.Existence.CoreStep1AuxB1

/-!
# `C¹` calculus on `ℝ³ × Y` for the Cartan steps (helper of `CoreStep1.lean`, lemma `codiff1_d_eq_neg_prodLaplacian`)

`contractX_reading`, `isSmoothForm_contractX` (`ι_{Xᵢ}` preserves `C^r` forms), `reading_line`,
`differentiableAt_line`, `xDeriv_contractX` (`∂ⱼ ι_{Xᵢ} = ι_{Xᵢ} ∂ⱼ`) and `contractX_mextDeriv1`, the
copy of `CoreProduct.contractX_mextDeriv` for `C¹` forms.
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

/-- the reading of `ι_{Xᵢ}ζ` near the centre of the chart is `ι_{Xᵢ}` of the reading. -/
theorem contractX_reading {k : ℕ} (ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (k + 1)) (i : Fin 3)
    (q : E3 × Y.ah.Y) :
    (contractX Y i ζ).inChartAt q =ᶠ[nhds (extChartAt 𝓘₇ q q)]
      fun y => (ζ.inChartAt q y).curryLeft (Xv i) := by
  have hz0t : extChartAt 𝓘₇ q q ∈ (extChartAt 𝓘₇ q).target := mem_extChartAt_target q
  filter_upwards [(isOpen_extChartAt_target q).mem_nhds hz0t] with z hz
  ext v
  have hD := mfderiv_chartSymm_X Y q z hz i
  simp only [TauCeti.RoughForm.inChartAt_apply, modelWithCornersSelf_coe, range_id, mfderivWithin_univ,
    ContinuousAlternatingMap.curryLeft_apply_apply, contractX, atPoint]
  refine congrArg (fun w => (ζ _) w) ?_
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · exact hD.symm
  · rfl

/-- `ι_{Xᵢ}` as a continuous linear map. -/
noncomputable def contrCLM (k : ℕ) (i : Fin 3) : Alt (k + 1) →L[ℝ] Alt k :=
  (ContinuousLinearMap.apply ℝ (Alt k) (Xv i)).comp
    (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E7) (F := ℝ) (n := k)).toContinuousLinearMap

theorem contrCLM_apply (k : ℕ) (i : Fin 3) (a : Alt (k + 1)) : contrCLM k i a = a.curryLeft (Xv i) := rfl

/-- Contraction with `Xᵢ` preserves `C^r` forms. -/
theorem isSmoothForm_contractX {r : WithTop ℕ∞} {k : ℕ}
    {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (k + 1)} (hζ : TauCeti.IsSmoothForm 𝓘₇ r ζ) (i : Fin 3) :
    TauCeti.IsSmoothForm 𝓘₇ r (contractX Y i ζ) := by
  refine TauCeti.IsSmoothForm.of_contDiffWithinAt_inChartAt_self (fun q => ?_)
  have h1 := hζ.contDiffWithinAt_inChartAt_self q
  have h2 : ContDiffWithinAt ℝ r (fun y => contrCLM k i (ζ.inChartAt q y)) (range 𝓘₇) (extChartAt 𝓘₇ q q) :=
    (contrCLM k i).contDiff.comp_contDiffWithinAt h1
  have hr := contractX_reading Y ζ i q
  refine h2.congr_of_eventuallyEq (hr.filter_mono nhdsWithin_le_nhds) hr.self_of_nhds


theorem reading_line {k : ℕ} (ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k) (i : Fin 3)
    (q : E3 × Y.ah.Y) (t : ℝ) :
    ζ.inChartAt q (extChartAt 𝓘₇ q q + t • Xv i) =
      atPoint ζ (q.1 + t • EuclideanSpace.single i 1, q.2) := by
  set ψ := extChartAt 𝓘₇ q with hψ
  set z0 := ψ q with hz0
  set X := Xv i with hX
  set R := ζ.inChartAt q with hR
  have hz0e : z0 = e37 (q.1, chartAt E4 q.2 q.2) := extChartAt_cp Y q q
  have h1 : e37.symm (z0 + t • X) = (q.1 + t • EuclideanSpace.single i 1, chartAt E4 q.2 q.2) := by
    rw [map_add, map_smul, hz0e, e37.symm_apply_apply, hX, Xv, e37.symm_apply_apply]
    simp
  have hmem : z0 + t • X ∈ ψ.target := by
    refine (mem_extChartAt_target_cp Y q _).2 ?_
    rw [h1]
    exact (chartAt E4 q.2).map_source (mem_chart_source E4 q.2)
  have hΦ : ψ.symm (z0 + t • X) = (q.1 + t • EuclideanSpace.single i 1, q.2) := by
    rw [hψ, extChartAt_symm_cp, h1]
    simp only
    rw [(chartAt E4 q.2).left_inv (mem_chart_source E4 q.2)]
  have hD := mfderiv_chartSymm_id Y q (z0 + t • X) hmem (by rw [← hψ, hΦ])
  rw [hR]
  ext v
  simp only [TauCeti.RoughForm.inChartAt_apply, modelWithCornersSelf_coe, range_id, mfderivWithin_univ, atPoint]
  rw [← hΦ]
  congr 1
  funext j
  exact hD (v j)

theorem differentiableAt_line {k : ℕ} {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k}
    (hζ : TauCeti.IsSmoothForm 𝓘₇ 1 ζ) (i : Fin 3) (q : E3 × Y.ah.Y) :
    DifferentiableAt ℝ (fun t : ℝ => atPoint ζ (q.1 + t • EuclideanSpace.single i 1, q.2)) 0 := by
  have hRd : DifferentiableAt ℝ (ζ.inChartAt q) (extChartAt 𝓘₇ q q) := by
    have := (hζ.contDiffWithinAt_inChartAt_self q).differentiableWithinAt (by simp)
    rw [ModelWithCorners.range_eq_univ, differentiableWithinAt_univ] at this
    exact this
  have hder : HasDerivAt (fun t : ℝ => extChartAt 𝓘₇ q q + t • Xv i) (Xv i) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (Xv i)).const_add (extChartAt 𝓘₇ q q)
  have hR0 : HasFDerivAt (ζ.inChartAt q) (fderiv ℝ (ζ.inChartAt q) (extChartAt 𝓘₇ q q))
      ((fun t : ℝ => extChartAt 𝓘₇ q q + t • Xv i) 0) := by
    simpa using hRd.hasFDerivAt
  have h := (hR0.comp_hasDerivAt (0:ℝ) hder).differentiableAt
  have hfun : (fun t : ℝ => atPoint ζ (q.1 + t • EuclideanSpace.single i 1, q.2)) =
      (ζ.inChartAt q) ∘ fun t : ℝ => extChartAt 𝓘₇ q q + t • Xv i :=
    funext fun t => (reading_line Y ζ i q t).symm
  rw [hfun]
  exact h

/-- `∂ⱼ` commutes with `ι_{Xᵢ}`. -/
theorem xDeriv_contractX {k : ℕ} {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (k + 1)}
    (hζ : TauCeti.IsSmoothForm 𝓘₇ 1 ζ) (i j : Fin 3) (q : E3 × Y.ah.Y) :
    xDeriv Y j (contractX Y i ζ) q = (xDeriv Y j ζ q).curryLeft (Xv i) := by
  have hd := (differentiableAt_line Y hζ j q).hasDerivAt
  have h2 := ((contrCLM k i).hasFDerivAt.comp_hasDerivAt (0:ℝ) hd)
  unfold xDeriv
  have hfun : (fun t : ℝ => atPoint (contractX Y i ζ) (q.1 + t • EuclideanSpace.single j 1, q.2)) =
      (contrCLM k i) ∘ fun t : ℝ => atPoint ζ (q.1 + t • EuclideanSpace.single j 1, q.2) := by
    funext t; rfl
  rw [hfun]
  rw [h2.deriv]
  rfl

theorem contractX_mextDeriv1 {k : ℕ} {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (k + 1)}
    (hζ : TauCeti.IsSmoothForm 𝓘₇ 1 ζ) (i : Fin 3) (q : E3 × Y.ah.Y) :
    atPoint (contractX Y i (TauCeti.mextDeriv ζ)) q =
      xDeriv Y i ζ q - atPoint (TauCeti.mextDeriv (contractX Y i ζ)) q := by
  set ψ := extChartAt 𝓘₇ q with hψ
  set z0 := ψ q with hz0
  set X := Xv i with hX
  set R := ζ.inChartAt q with hR
  have hz0e : z0 = e37 (q.1, chartAt E4 q.2 q.2) := extChartAt_cp Y q q
  have hz0t : z0 ∈ ψ.target := mem_extChartAt_target q
  -- R differentiable at z0
  have hRd : DifferentiableAt ℝ R z0 := by
    have := (hζ.contDiffWithinAt_inChartAt_self q).differentiableWithinAt (by simp)
    rw [ModelWithCorners.range_eq_univ, differentiableWithinAt_univ] at this
    exact this
  -- Cartan, flat
  have hflat := TauCeti.lieDerivForm_eq_curryLeft_extDeriv_add (V := fun _ : E7 => X) (x := z0) hRd
    (differentiableAt_const X)
  have hflat' : fderiv ℝ R z0 X = (extDeriv R z0).curryLeft X +
      extDeriv (fun y => (R y).curryLeft X) z0 := by
    rw [← hflat]
    simp [TauCeti.lieDerivForm]
  have hd : TauCeti.mextDeriv ζ q = extDeriv R z0 := TauCeti.mextDeriv_eq_extDeriv_inChartAt ζ q
  have hd2 : TauCeti.mextDeriv (contractX Y i ζ) q = extDeriv ((contractX Y i ζ).inChartAt q) z0 :=
    TauCeti.mextDeriv_eq_extDeriv_inChartAt _ q
  -- the contraction commutes with the reading near z0
  have hC : (contractX Y i ζ).inChartAt q =ᶠ[nhds z0] fun y => (R y).curryLeft X := by
    filter_upwards [(isOpen_extChartAt_target q).mem_nhds hz0t] with z hz
    ext v
    have hD := mfderiv_chartSymm_X Y q z hz i
    rw [hR]
    simp only [TauCeti.RoughForm.inChartAt_apply, modelWithCornersSelf_coe, range_id, mfderivWithin_univ,
      ContinuousAlternatingMap.curryLeft_apply_apply, contractX, atPoint]
    refine congrArg (fun w => (ζ _) w) ?_
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact hD.symm
    · rfl
  have hline : ∀ t : ℝ, R (z0 + t • X) = atPoint ζ (q.1 + t • EuclideanSpace.single i 1, q.2) := by
    intro t
    have h1 : e37.symm (z0 + t • X) = (q.1 + t • EuclideanSpace.single i 1, chartAt E4 q.2 q.2) := by
      rw [map_add, map_smul, hz0e, e37.symm_apply_apply, hX, Xv, e37.symm_apply_apply]
      simp
    have hmem : z0 + t • X ∈ ψ.target := by
      refine (mem_extChartAt_target_cp Y q _).2 ?_
      rw [h1]
      exact (chartAt E4 q.2).map_source (mem_chart_source E4 q.2)
    have hΦ : ψ.symm (z0 + t • X) = (q.1 + t • EuclideanSpace.single i 1, q.2) := by
      rw [hψ, extChartAt_symm_cp, h1]
      simp only
      rw [(chartAt E4 q.2).left_inv (mem_chart_source E4 q.2)]
    have hD := mfderiv_chartSymm_id Y q (z0 + t • X) hmem (by rw [← hψ, hΦ]) 
    rw [hR]
    ext v
    simp only [TauCeti.RoughForm.inChartAt_apply, modelWithCornersSelf_coe, range_id, mfderivWithin_univ, atPoint]
    rw [← hΦ]
    congr 1
    funext j
    exact hD (v j)
  have hx : xDeriv Y i ζ q = fderiv ℝ R z0 X := by
    have hder : HasDerivAt (fun t : ℝ => z0 + t • X) X 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const X).const_add z0
    have hR0 : HasFDerivAt R (fderiv ℝ R z0) ((fun t : ℝ => z0 + t • X) 0) := by
      simpa using hRd.hasFDerivAt
    have h := hR0.comp_hasDerivAt (0:ℝ) hder
    have hfun : (fun t : ℝ => atPoint ζ (q.1 + t • EuclideanSpace.single i 1, q.2)) =
        R ∘ fun t : ℝ => z0 + t • X := funext fun t => (hline t).symm
    unfold xDeriv
    rw [hfun]
    exact h.deriv
  show ((TauCeti.mextDeriv ζ q : Alt (k+1+1)).curryLeft X : Alt (k+1)) = _
  have hd2' : atPoint (TauCeti.mextDeriv (contractX Y i ζ)) q = extDeriv (fun y => (R y).curryLeft X) z0 :=
    hd2.trans hC.extDeriv_eq
  rw [hd, hd2', hx, hflat']
  abel

end CoreStep1AuxB
end Existence
end EinsteinSmallDiameter
