import EinsteinSmallDiameter.Existence.CoreProduct

/-!
# Helpers of `CoreHodgeN.lean` (first group), part 4: the `xᵢ`-derivative along a line

* `chna_line_hasDeriv`: for a smooth form `ζ`, `t ↦ ζ(x + t eᵢ, y)` has derivative `xDeriv i ζ (x, y)` at `0`,
  and `xDeriv i ζ q = D(ζ̃)(z₀)(Xᵢ)` for the chart reading `ζ̃` at `q` (extracted from the proof of
  `CoreProduct.contractX_mextDeriv`);
* `chna_xDeriv_clm`: `xDeriv` commutes with a continuous linear map applied pointwise along the line;
* `chna_contractX_mextDeriv_zero`: Cartan for `0`-forms, `ι_{Xᵢ} df = ∂ᵢ f`.
-/

open scoped ContDiff Manifold Topology
open Set

namespace EinsteinSmallDiameter
namespace Existence
namespace CoreHodgeNAuxA4

open Construction CoreProduct

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable (Y : CoreY)

theorem chna_line (k : ℕ) {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k}
    (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ) (i : Fin 3) (q : E3 × Y.ah.Y) :
    DifferentiableAt ℝ (ζ.inChartAt q) (extChartAt 𝓘₇ q q) ∧
    xDeriv Y i ζ q = fderiv ℝ (ζ.inChartAt q) (extChartAt 𝓘₇ q q) (Xv i) ∧
    HasDerivAt (fun t : ℝ => atPoint ζ (q.1 + t • EuclideanSpace.single i 1, q.2))
      (xDeriv Y i ζ q) 0 := by
  set ψ := extChartAt 𝓘₇ q with hψ
  set z0 := ψ q with hz0
  set X := Xv i with hX
  set R := ζ.inChartAt q with hR
  have hz0e : z0 = e37 (q.1, chartAt E4 q.2 q.2) := extChartAt_cp Y q q
  have hRd : DifferentiableAt ℝ R z0 := by
    have := (hζ.contDiffWithinAt_inChartAt_self q).differentiableWithinAt (by simp)
    rw [ModelWithCorners.range_eq_univ, differentiableWithinAt_univ] at this
    exact this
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
  have hder : HasDerivAt (fun t : ℝ => z0 + t • X) X 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const X).const_add z0
  have hR0 : HasFDerivAt R (fderiv ℝ R z0) ((fun t : ℝ => z0 + t • X) 0) := by
    simpa using hRd.hasFDerivAt
  have h := hR0.comp_hasDerivAt (0:ℝ) hder
  have hfun : (fun t : ℝ => atPoint ζ (q.1 + t • EuclideanSpace.single i 1, q.2)) =
      R ∘ fun t : ℝ => z0 + t • X := funext fun t => (hline t).symm
  have hx : xDeriv Y i ζ q = fderiv ℝ R z0 X := by
    unfold xDeriv
    rw [hfun]
    exact h.deriv
  refine ⟨hRd, hx, ?_⟩
  rw [hx, hfun]
  exact h

/-- `xDeriv` commutes with a continuous linear map applied pointwise along the line. -/
theorem chna_xDeriv_clm {a b : ℕ} (L : Alt a →L[ℝ] Alt b) {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ a}
    (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ) {ξ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ b}
    (i : Fin 3) (q : E3 × Y.ah.Y)
    (hξ : ∀ t : ℝ, atPoint ξ (q.1 + t • EuclideanSpace.single i 1, q.2) =
      L (atPoint ζ (q.1 + t • EuclideanSpace.single i 1, q.2))) :
    xDeriv Y i ξ q = L (xDeriv Y i ζ q) := by
  have h := (chna_line Y a hζ i q).2.2
  have h2 := (L.hasFDerivAt (x := atPoint ζ (q.1 + (0 : ℝ) • EuclideanSpace.single i 1, q.2))).comp_hasDerivAt
    (0 : ℝ) h
  unfold xDeriv
  have hfun : (fun t : ℝ => atPoint ξ (q.1 + t • EuclideanSpace.single i 1, q.2)) =
      L ∘ fun t : ℝ => atPoint ζ (q.1 + t • EuclideanSpace.single i 1, q.2) :=
    funext hξ
  rw [hfun]
  exact h2.deriv

/-- `f ↦ f.curryLeft v` as a continuous linear map `Alt (k+1) → Alt k`. -/
noncomputable def chna_curryCLM {k : ℕ} (v : E7) : Alt (k + 1) →L[ℝ] Alt k :=
  (ContinuousLinearMap.apply ℝ (Alt k) v).comp
    (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E7) (F := ℝ) (n := k)).toContinuousLinearMap

theorem chna_curryCLM_apply {k : ℕ} (v : E7) (f : Alt (k + 1)) : chna_curryCLM v f = f.curryLeft v := rfl

/-- Contraction with `Xᵢ` preserves smoothness. -/
theorem chna_contractX_smooth {k : ℕ} {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (k + 1)}
    (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ) (i : Fin 3) :
    TauCeti.IsSmoothForm 𝓘₇ ∞ (contractX Y i ζ) := by
  refine TauCeti.IsSmoothForm.of_contDiffWithinAt_inChartAt_self (fun q => ?_)
  rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ]
  set ψ := extChartAt 𝓘₇ q with hψ
  set z0 := ψ q with hz0
  set X := Xv i with hX
  set R := ζ.inChartAt q with hR
  have hz0t : z0 ∈ ψ.target := mem_extChartAt_target q
  have hRc : ContDiffAt ℝ ∞ R z0 := by
    have := hζ.contDiffWithinAt_inChartAt_self q
    rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at this
    exact this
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
  exact ((chna_curryCLM (k := k) X).contDiff.contDiffAt.comp z0 hRc).congr_of_eventuallyEq hC

/-- Cartan for `0`-forms: `ι_{Xᵢ}(df) = ∂ᵢ f` (the degree-`0` case that `contractX_mextDeriv` does not cover). -/
theorem chna_contractX_mextDeriv_zero {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 0}
    (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ) (i : Fin 3) (q : E3 × Y.ah.Y) :
    atPoint (contractX Y i (TauCeti.mextDeriv ζ)) q = xDeriv Y i ζ q := by
  rw [(chna_line Y 0 hζ i q).2.1]
  have hd : TauCeti.mextDeriv ζ q = extDeriv (ζ.inChartAt q) (extChartAt 𝓘₇ q q) :=
    TauCeti.mextDeriv_eq_extDeriv_inChartAt ζ q
  ext v
  show (TauCeti.mextDeriv ζ q) (Fin.cons (Xv i) v) = _
  rw [hd]
  have h : (ContinuousAlternatingMap.alternatizeUncurryFin
      (fderiv ℝ (ζ.inChartAt q) (extChartAt 𝓘₇ q q)) : Alt (0 + 1)) (Fin.cons (Xv i) v) =
      fderiv ℝ (ζ.inChartAt q) (extChartAt 𝓘₇ q q) (Xv i) v := by
    rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.val_zero, pow_zero,
      one_smul, Fin.cons_zero]
    congr 1
  exact h

end CoreHodgeNAuxA4
end Existence
end EinsteinSmallDiameter
