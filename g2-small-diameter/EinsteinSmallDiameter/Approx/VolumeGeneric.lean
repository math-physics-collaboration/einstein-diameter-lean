import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Generic volume tools

Two library-level statements used by the volume bounds:

* `vg_image_le_lintegral` — **upper bound without global injectivity**: for a map `f : F → M` that is differentiable
  and LOCALLY injective at every point of a measurable carrier `s`, `vol(f '' s) ≤ ∫_s J_b f`. (Tau Ceti has the
  equality for `InjOn f s`, `Module.Basis.setLIntegral_riemannianVolume_image_of_injOn`; Mathlib's
  `addHaar_image_le_lintegral_abs_det_fderiv` is Euclidean and has no weight.)
* `vg_det_gram_le` — Gram determinants are monotone under a quadratic-form inequality (Tau Ceti
  `Matrix.PosSemidef.det_le_det`).
-/

open MeasureTheory Set Filter Bundle
open scoped ENNReal Manifold Topology MatrixOrder

namespace EinsteinSmallDiameter
namespace Approx

/-- Change of variables as an inequality for locally injective maps.
Proof plan: for `x ∈ s` pick an open `V_x ∋ x` with `InjOn f V_x` (shrink to `interior`); `F` is second countable
(finite-dimensional), so countably many `V_{x_n}` cover `s` (`TopologicalSpace.isOpen_iUnion_countable` or
`isLindelof_of_secondCountable`). Put `s_n = s ∩ V_{x_n} \ ⋃_{m<n} V_{x_m}` (`disjointed`): measurable, pairwise
disjoint, union `s`, `InjOn f s_n`. Then `vol(f '' s) ≤ ∑ vol(f '' s_n)` (`image_iUnion`, `measure_iUnion_le`), each term
`= ∫_{s_n} J` by `Module.Basis.setLIntegral_riemannianVolume_image_of_injOn` with `φ = 1`, and
`∑ ∫_{s_n} J = ∫_s J` (`lintegral_iUnion`). -/
theorem vg_image_le_lintegral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ F) (hdim : Module.finrank ℝ F = Module.finrank ℝ E)
    {f : F → M} {s : Set F} (hs : MeasurableSet s)
    (hloc : ∀ x ∈ s, ∃ V ∈ 𝓝 x, InjOn f V)
    (hf : ∀ x ∈ s, MDifferentiableAt 𝓘(ℝ, F) I f x) :
    TauCeti.riemannianVolume I M (f '' s) ≤
      ∫⁻ x in s, ENNReal.ofReal (TauCeti.riemannianJacobian (I := I) b f x) ∂b.addHaar := by
  have : FiniteDimensional ℝ F := b.finiteDimensional_of_finite
  have : SecondCountableTopology F := inferInstance
  choose! V hV hVi using hloc
  obtain ⟨t, hts, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun x => interior (V x)) (s := s)
    (fun x hx => mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr (hV x hx)))
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  have htne : t.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    have := hcov hx
    simp only [mem_iUnion] at this
    obtain ⟨y, hy, _⟩ := this
    exact ⟨y, hy⟩
  obtain ⟨g, hg⟩ := htc.exists_eq_range htne
  have hgs : ∀ n, g n ∈ s := fun n => hts (hg ▸ mem_range_self n)
  let A : ℕ → Set F := fun n => s ∩ interior (V (g n))
  have hA : ∀ n, MeasurableSet (A n) := fun n => hs.inter isOpen_interior.measurableSet
  have hAU : ⋃ n, A n = s := by
    apply Subset.antisymm
    · exact iUnion_subset fun n => inter_subset_left
    · intro x hx
      have := hcov hx
      simp only [mem_iUnion] at this
      obtain ⟨y, hy, hxy⟩ := this
      rw [hg] at hy
      obtain ⟨n, rfl⟩ := hy
      exact mem_iUnion.mpr ⟨n, hx, hxy⟩
  have hAi : ∀ n, InjOn f (A n) := fun n => (hVi _ (hgs n)).mono (inter_subset_right.trans interior_subset)
  have hB : ∀ n, MeasurableSet (disjointed A n) := MeasurableSet.disjointed hA
  have hBd : Pairwise (Function.onFun Disjoint (disjointed A)) := disjoint_disjointed A
  have hBU : ⋃ n, disjointed A n = s := by rw [iUnion_disjointed, hAU]
  have hBi : ∀ n, InjOn f (disjointed A n) := fun n => (hAi n).mono (disjointed_subset A n)
  calc TauCeti.riemannianVolume I M (f '' s)
      = TauCeti.riemannianVolume I M (⋃ n, f '' disjointed A n) := by rw [← image_iUnion, hBU]
    _ ≤ ∑' n, TauCeti.riemannianVolume I M (f '' disjointed A n) := measure_iUnion_le _
    _ = ∑' n, ∫⁻ x in disjointed A n, ENNReal.ofReal (TauCeti.riemannianJacobian (I := I) b f x) ∂b.addHaar := by
        congr 1; ext n
        have := b.setLIntegral_riemannianVolume_image_of_injOn hdim (hB n) (hBi n)
          (fun x hx => hf x ((disjointed_subset A n hx).1)) 1
        simpa using this
    _ = ∫⁻ x in s, ENNReal.ofReal (TauCeti.riemannianJacobian (I := I) b f x) ∂b.addHaar := by
        rw [← hBU, lintegral_iUnion hB hBd]

/-- Quadratic form of a Gram matrix. -/
theorem vg_gram_quad {n : Type*} [Fintype n] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u : n → V) (x : n → ℝ) :
    x ⬝ᵥ Matrix.mulVec (Matrix.of fun i j ↦ B (u i) (u j)) x = B (∑ i, x i • u i) (∑ i, x i • u i) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, map_sum, LinearMap.sum_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- If `0 ≤ B₁(v,v) ≤ A·B₂(v,v)` for symmetric bilinear forms, then
`det(B₁(uᵢ,uⱼ)) ≤ Aⁿ det(B₂(uᵢ,uⱼ))`.
Proof plan: `G₁ = (B₁(uᵢ,uⱼ))`, `G₂` likewise; `G₁` is positive semidefinite and `A•G₂ − G₁` too (the quadratic
form at `x` is `A·B₂(w,w) − B₁(w,w)` with `w = ∑ xᵢuᵢ`, bilinearity: `Matrix.PosSemidef` via `dotProduct`/`Finset.sum`
expansions, `Matrix.posSemidef_iff_dotProduct_mulVec`-type lemma); `Matrix.PosSemidef.det_le_det` (Tau Ceti,
`TauCeti/Analysis/Matrix/PosSemidef/Determinant.lean`) gives `det G₁ ≤ det (A•G₂) = Aⁿ det G₂` (`Matrix.det_smul`). -/
theorem vg_det_gram_le {n : Type*} [Fintype n] [DecidableEq n] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B₁ B₂ : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hs₁ : ∀ u v, B₁ u v = B₁ v u) (hs₂ : ∀ u v, B₂ u v = B₂ v u)
    (hpos : ∀ v, 0 ≤ B₁ v v) {A : ℝ} (hA : 0 ≤ A) (hle : ∀ v, B₁ v v ≤ A * B₂ v v) (u : n → V) :
    (Matrix.of fun i j ↦ B₁ (u i) (u j)).det ≤ A ^ Fintype.card n * (Matrix.of fun i j ↦ B₂ (u i) (u j)).det := by
  set G₁ : Matrix n n ℝ := Matrix.of fun i j ↦ B₁ (u i) (u j) with hG₁
  set G₂ : Matrix n n ℝ := Matrix.of fun i j ↦ B₂ (u i) (u j) with hG₂
  have h1 : G₁.IsHermitian := by
    ext i j; simp [hG₁, Matrix.conjTranspose_apply, hs₁]
  have hP₁ : G₁.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg h1 fun x => ?_
    have hsx : star x = x := by ext; simp
    rw [hsx]
    have e1 := vg_gram_quad B₁ u x
    rw [hG₁, e1]; exact hpos _
  have hD : (A • G₂ - G₁).PosSemidef := by
    have h2 : (A • G₂ - G₁).IsHermitian := by
      ext i j; simp [hG₁, hG₂, Matrix.conjTranspose_apply, hs₁ (u j), hs₂ (u j)]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg h2 fun x => ?_
    have hsx : star x = x := by ext; simp
    rw [hsx]
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, hG₁, hG₂, smul_eq_mul]
    have e1 := vg_gram_quad B₁ u x
    have e2 := vg_gram_quad B₂ u x
    rw [e1, e2]; linarith [hle (∑ i, x i • u i)]
  have hle' : G₁ ≤ A • G₂ := by
    rw [Matrix.le_iff]; exact hD
  have := hP₁.det_le_det hle'
  simpa [Matrix.det_smul] using this

end Approx
end EinsteinSmallDiameter
