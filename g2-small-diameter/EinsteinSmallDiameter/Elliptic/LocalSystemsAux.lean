import TauCeti.Analysis.Pseudodifferential.EllipticRegularity.Basic
import TauCeti.Analysis.Pseudodifferential.Symbol.Differential
import TauCeti.Analysis.Pseudodifferential.DistributionalRegularity
import TauCeti.Analysis.Sobolev.BesselPotential.Postcomp

/-!
# Auxiliary lemmas for `Elliptic/LocalSystems.lean` (interior regularity for square systems)

Stage 1: matrix-coefficient differential symbols acting on vector-valued Bessel-potential spaces,
coordinates of vector-valued tempered distributions, ellipticity of the matrix symbol.
This file does not import `LocalSystems.lean` (which imports the final assembly); the value
space `ℂᴺ` is written `EuclideanSpace ℂ (Fin N)` (it is `Elliptic.CV N` by definition).
-/

open scoped BesselPotentialSpace SchwartzMap ContDiff Distributions Manifold LineDeriv
  RealInnerProductSpace

namespace EinsteinSmallDiameter
namespace Elliptic

open TauCeti MeasureTheory

section A1
variable {n : ℕ} {ι : Type*} {k : ι → ℕ} {F : Type*} [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **Differential operators with matrix coefficients on Bessel-potential spaces.** For the
coefficients `h i • E i` (scalar function of temperate growth times a constant operator `E i`
of `F`) whose symbol has compact spatial support, the extension `H^r → H^{r-m}` of the
quantization of the classical symbol is the differential operator on tempered distributions:
`u ↦ ∑ i, E i (h i ∂^{v i} u)`. The matrix analogue of
`TauCeti.ClassicalSymbol.toDistr_quantizeSobolev_ofDifferentialSymbol`, proved the same way. -/
theorem toDistr_quantizeSobolev_ofDifferentialSymbol_mat (m : ℕ) (s : Finset ι)
    (v : ∀ i, Fin (k i) → CoordinateSpace n) (E : ι → F →L[ℂ] F)
    {h : ι → CoordinateSpace n → ℂ} (hh : ∀ i ∈ s, (h i).HasTemperateGrowth)
    (hk : ∀ i ∈ s, k i ≤ m)
    (hc : (ClassicalSymbol.ofDifferentialSymbol m s v (fun i x ↦ h i x • E i)
      (fun i hi ↦ (hh i hi).1.smul contDiff_const) hk).toSymbol.HasCompactSpatialSupport)
    (r : ℝ) (u : H^{r}(CoordinateSpace n, F)) :
    ((ClassicalSymbol.ofDifferentialSymbol m s v (fun i x ↦ h i x • E i) _ hk).toSymbol.quantizeSobolev
        hc r u).toDistr =
      ∑ i ∈ s, PointwiseConvergenceCLM.postcomp _ (E i)
        (TemperedDistribution.smulLeftCLM F (h i) (∂^{v i} u.toDistr)) := by
  refine congrFun ((SchwartzMap.denseRange_toBesselPotentialSpaceCLM (p := 2) r
    ENNReal.ofNat_ne_top).equalizer
    (BesselPotentialSpace.continuous_toDistr.comp (ContinuousLinearMap.continuous _))
    (continuous_finsetSum _ fun i _ ↦ (ContinuousLinearMap.continuous _).comp
      ((ContinuousLinearMap.continuous _).comp
      ((LineDeriv.continuous_iteratedLineDerivOp _).comp BesselPotentialSpace.continuous_toDistr)))
    (funext fun u ↦ ?_)) u
  ext φ
  simp only [Function.comp_apply, Symbol.toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply,
    ClassicalSymbol.quantizeSchwartzValue_ofDifferentialSymbol,
    SchwartzMap.toDistr_toBesselPotentialSpaceCLM]
  rw [_root_.sum_apply]
  simp only [PointwiseConvergenceCLM.postcomp_apply_apply,
    TemperedDistribution.iteratedLineDerivOp_toTemperedDistributionCLM_eq,
    TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq,
    SchwartzMap.toTemperedDistributionCLM_apply_apply]
  have hint (i : ι) (hi : i ∈ s) : Integrable fun x ↦
      φ x • (SchwartzMap.smulLeftCLM F (h i) (∂^{v i} u)) x :=
    (SchwartzMap.integrable _).smul_of_top_right (φ.memLp ⊤)
  rw [Finset.sum_congr rfl fun i hi ↦ ((E i).integral_comp_comm (hint i hi)).symm,
    ← integral_finsetSum s fun i hi ↦ (E i).integrable_comp (hint i hi)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [SchwartzMap.smulLeftCLM_apply_apply (hh i hi)]
  simp [map_smul]

end A1

section A2
variable {n : ℕ} {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- Applying a continuous linear map to the values commutes with iterated derivatives. -/
theorem postcomp_iteratedLineDerivOp (L : F →L[ℂ] G) {k : ℕ} (m : Fin k → CoordinateSpace n)
    (f : 𝓢'(CoordinateSpace n, F)) :
    PointwiseConvergenceCLM.postcomp _ L (∂^{m} f) =
      ∂^{m} (PointwiseConvergenceCLM.postcomp _ L f) := by
  ext u
  simp only [PointwiseConvergenceCLM.postcomp_apply_apply,
    TemperedDistribution.iteratedLineDerivOp_apply_apply, map_smul]

/-- Applying a continuous linear map to the values commutes with multiplication by a function. -/
theorem postcomp_smulLeftCLM (L : F →L[ℂ] G) (g : CoordinateSpace n → ℂ)
    (f : 𝓢'(CoordinateSpace n, F)) :
    PointwiseConvergenceCLM.postcomp _ L (TemperedDistribution.smulLeftCLM F g f) =
      TemperedDistribution.smulLeftCLM G g (PointwiseConvergenceCLM.postcomp _ L f) := by
  ext u
  simp only [PointwiseConvergenceCLM.postcomp_apply_apply,
    TemperedDistribution.smulLeftCLM_apply_apply]

/-- The `i`-th coordinate functional of `ℂᴺ`. -/
noncomputable def coordC {N : ℕ} (i : Fin N) : EuclideanSpace ℂ (Fin N) →L[ℂ] ℂ :=
  ((EuclideanSpace.basisFun (Fin N) ℂ).toBasis.coord i).toContinuousLinearMap

/-- The `(j, i)` matrix unit of `ℂᴺ`: sends `e_i` to `e_j`. -/
noncomputable def matUnit {N : ℕ} (j i : Fin N) :
    EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  (ContinuousLinearMap.toSpanSingleton ℂ
    (EuclideanSpace.single j (1 : ℂ) : EuclideanSpace ℂ (Fin N))).comp (coordC i)

theorem coordC_matUnit {N : ℕ} (k j i : Fin N) (w : EuclideanSpace ℂ (Fin N)) :
    coordC k (matUnit j i w) = if k = j then coordC i w else 0 := by
  by_cases h : k = j
  · subst h; simp [coordC, matUnit]
  · simp [coordC, matUnit, h]

theorem postcomp_coordC_matUnit {N : ℕ} (k j i : Fin N)
    (T : 𝓢'(CoordinateSpace n, EuclideanSpace ℂ (Fin N))) :
    PointwiseConvergenceCLM.postcomp _ (coordC k)
        (PointwiseConvergenceCLM.postcomp _ (matUnit j i) T) =
      if k = j then PointwiseConvergenceCLM.postcomp _ (coordC i) T else 0 := by
  ext u
  by_cases h : k = j
  · simp only [PointwiseConvergenceCLM.postcomp_apply_apply, coordC_matUnit, h, ite_true]
  · simp only [PointwiseConvergenceCLM.postcomp_apply_apply, coordC_matUnit, h, ite_false]
    rfl

end A2

/-! ### Ellipticity of the matrix symbol -/

theorem matUnit_apply_ofLp {N : ℕ} (k j i : Fin N) (w : EuclideanSpace ℂ (Fin N)) :
    (matUnit j i w).ofLp k = if k = j then w.ofLp i else 0 := by
  by_cases h : k = j
  · subst h; simp [matUnit, coordC]
  · simp [matUnit, coordC, h]

section A3pre
theorem isInvertible_of_isUnit' {N : ℕ} {f : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)} (h : IsUnit f) : f.IsInvertible := by
  obtain ⟨u, rfl⟩ := h
  refine ⟨ContinuousLinearEquiv.equivOfInverse u.val u⁻¹.val (fun x => ?_) (fun x => ?_), ?_⟩
  · simpa using congrArg (fun T : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) => T x) u.inv_mul
  · simpa using congrArg (fun T : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) => T x) u.mul_inv
  · ext x; rfl

section A3
variable {n N : ℕ} {τ : Type*}

/-- Matrix-unit coefficients of a system. -/
noncomputable abbrev sysCoeff (β : Fin N × Fin N × τ → CoordinateSpace n → ℂ) :
    Fin N × Fin N × τ → CoordinateSpace n → EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  fun p y => β p y • matUnit p.2.1 p.1

theorem isInvertible_differentialSymbol_sys (s : Finset τ) {k : τ → ℕ}
    (m : ∀ a, Fin (k a) → CoordinateSpace n) (M : ℕ)
    (β : Fin N × Fin N × τ → CoordinateSpace n → ℂ) (y ξ : CoordinateSpace n)
    (h : (Matrix.of fun i j : Fin N => ∑ a ∈ s with k a = M,
      β (i, j, a) y * ∏ l, (⟪m a l, ξ⟫ : ℂ)).det ≠ 0) :
    (differentialSymbol {p ∈ (Finset.univ ×ˢ Finset.univ ×ˢ s : Finset (Fin N × Fin N × τ)) | k p.2.2 = M}
      (fun p => m p.2.2) (sysCoeff β) (y, ξ)).IsInvertible := by
  set A : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j : Fin N => ∑ a ∈ s with k a = M,
      β (i, j, a) y * ∏ l, (⟪m a l, ξ⟫ : ℂ)
  set B : Matrix (Fin N) (Fin N) ℂ := (Complex.I ^ M) • A.transpose with hB
  have hU : IsUnit (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) B) := by
    refine IsUnit.map _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 ?_))
    rw [hB, Matrix.det_smul, Matrix.det_transpose]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ Complex.I_ne_zero)) h
  convert isInvertible_of_isUnit' hU using 1
  ext w j
  rw [Matrix.ofLp_toEuclideanCLM]
  simp only [differentialSymbol_def, sysCoeff, ContinuousLinearMap.coe_sum', ContinuousLinearMap.coe_smul',
    WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, matUnit_apply_ofLp, smul_eq_mul,
    Matrix.mulVec, dotProduct, hB, A, Matrix.transpose_apply, Matrix.smul_apply, Matrix.of_apply]
  simp only [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j (fun j' _ hj' => Finset.sum_eq_zero fun a _ => by simp [Ne.symm hj'])
    (by simp)]
  simp only [if_true, eq_self_iff_true]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with hka
  · have hp : Complex.I ^ k a = Complex.I ^ M := by rw [hka]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hp]
    simp only [real_inner_comm]
    ring
  · simp

end A3
end A3pre

end Elliptic
end EinsteinSmallDiameter
