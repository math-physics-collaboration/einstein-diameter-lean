import EinsteinSmallDiameter.Existence.SolvInstOpsAux

/-!
# Square-ization, direct sums

Local (hence global) Sobolev regularity of a distribution on a direct-sum bundle is read on the
summands.  The direct sum is *abstract* (smooth bundle maps `pₖ : V₃ → Vₖ`, `iₖ : Vₖ → V₃` with
`i₁ p₁ + i₂ p₂ = id`; the Whitney sum `Bundle.Prod` is an instance), and the summand of a
distribution `T` is its push-forward `pushD p T = T ∘ (ψ ↦ ψ ∘ p)`.  The Sobolev partitions on the
three bundles are arbitrary (`memSobolev_iff_forall_isLocallySobolevAt` is partition free).
-/
open Bundle Set Filter
open scoped ContDiff Manifold Distributions CompactConvergenceCLM Topology
set_option warn.classDefReducibility false
namespace EinsteinSmallDiameter
namespace Existence
namespace SolvSymbSq
open TauCeti TauCeti.BundleTest SolvOpsAux

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [SigmaCompactSpace M] [LindelofSpace M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)] [∀ x, TopologicalSpace (V₁ x)]
  [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul ℝ (V₁ x)]
  [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁] [ContMDiffVectorBundle ∞ F₁ V₁ 𝓘(ℝ, CoordinateSpace n)]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)] [∀ x, TopologicalSpace (V₂ x)]
  [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)]
  [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂] [ContMDiffVectorBundle ∞ F₂ V₂ 𝓘(ℝ, CoordinateSpace n)]
  {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [FiniteDimensional ℝ F₃]
  {V₃ : M → Type*} [TopologicalSpace (TotalSpace F₃ V₃)]
  [∀ x, AddCommGroup (V₃ x)] [∀ x, Module ℝ (V₃ x)] [∀ x, TopologicalSpace (V₃ x)]
  [∀ x, IsTopologicalAddGroup (V₃ x)] [∀ x, ContinuousSMul ℝ (V₃ x)]
  [FiberBundle F₃ V₃] [VectorBundle ℝ F₃ V₃] [ContMDiffVectorBundle ∞ F₃ V₃ 𝓘(ℝ, CoordinateSpace n)]

/-- Push-forward of distributions along a smooth bundle map. -/
noncomputable def pushD {A : (x : M) → V₁ x →L[ℝ] V₂ x} (hA : SmoothHom n F₁ F₂ A) :
    (BundleTest 𝓘(ℝ, CoordinateSpace n) (F₁ →L[ℝ] ℝ)
      (fun x ↦ V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) →L_c[ℝ] ℝ) →L[ℝ]
    (BundleTest 𝓘(ℝ, CoordinateSpace n) (F₂ →L[ℝ] ℝ)
      (fun x ↦ V₂ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) →L_c[ℝ] ℝ) :=
  localOperatorDualCLM (ptDual hA)
    (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (ptDual_mem hA))

theorem isLocallySobolevAt_pushD {A : (x : M) → V₁ x →L[ℝ] V₂ x} (hA : SmoothHom n F₁ F₂ A)
    {s : ℝ} {T : BundleTest 𝓘(ℝ, CoordinateSpace n) (F₁ →L[ℝ] ℝ)
      (fun x ↦ V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) →L_c[ℝ] ℝ} {x : M}
    (h : IsLocallySobolevAt s T x) : IsLocallySobolevAt s (pushD hA T) x := by
  have := h.localOperatorDualCLM (ptDual_mem hA)
  simpa [pushD] using this

theorem pushD_comp {A : (x : M) → V₁ x →L[ℝ] V₂ x} {B : (x : M) → V₂ x →L[ℝ] V₃ x}
    (hA : SmoothHom n F₁ F₂ A) (hB : SmoothHom n F₂ F₃ B) {C : (x : M) → V₁ x →L[ℝ] V₃ x}
    (hC : SmoothHom n F₁ F₃ C) (hAB : ∀ x v, B x (A x v) = C x v)
    (T : BundleTest 𝓘(ℝ, CoordinateSpace n) (F₁ →L[ℝ] ℝ)
      (fun x ↦ V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) →L_c[ℝ] ℝ) :
    pushD hB (pushD hA T) = pushD hC T := by
  have h : ptDual hA ∘ₗ ptDual hB = ptDual hC := by
    ext ψ x : 2
    simp only [LinearMap.comp_apply, ptDual_apply]
    ext v
    simp [hAB]
  have hl := localOperatorDualCLM_comp (G := ℝ) (P := ptDual hB) (Q := ptDual hA)
    (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (ptDual_mem hA))
    (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (ptDual_mem hB))
  have hc : ∀ (P P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₃ →L[ℝ] ℝ,
        fun x ↦ V₃ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x⟯ →ₗ[ℝ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₁ →L[ℝ] ℝ,
        fun x ↦ V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x⟯) (e : P = P') hP hP',
      localOperatorDualCLM (G := ℝ) P hP = localOperatorDualCLM (G := ℝ) P' hP' := by
    intro P P' e hP hP'; subst e; rfl
  have h2 := hc _ _ h.symm (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq
      (ptDual_mem hC)) (TauCeti.apply_eq_zero_of_local_comp
    (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (ptDual_mem hA))
    (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (ptDual_mem hB)))
  unfold pushD
  rw [h2, hl]
  rfl

theorem pushD_add {A A' C : (x : M) → V₁ x →L[ℝ] V₂ x}
    (hA : SmoothHom n F₁ F₂ A) (hA' : SmoothHom n F₁ F₂ A') (hC : SmoothHom n F₁ F₂ C)
    (hsum : ∀ x v, A x v + A' x v = C x v)
    (T : BundleTest 𝓘(ℝ, CoordinateSpace n) (F₁ →L[ℝ] ℝ)
      (fun x ↦ V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) →L_c[ℝ] ℝ)
    : pushD hC T = pushD hA T + pushD hA' T := by
  have h : ptDual hA + ptDual hA' = ptDual hC := by
    ext ψ x : 2
    simp only [LinearMap.add_apply, ptDual_apply]
    ext v : 1
    rw [ContinuousLinearMap.comp_apply, ← hsum x v, map_add]
    rfl
  have hl := localOperatorDualCLM_add (G := ℝ) (P := ptDual hA) (P' := ptDual hA')
    (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (ptDual_mem hA))
    (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (ptDual_mem hA'))
  have hc : ∀ (P P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₂ →L[ℝ] ℝ,
        fun x ↦ V₂ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x⟯ →ₗ[ℝ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₁ →L[ℝ] ℝ,
        fun x ↦ V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x⟯) (e : P = P') hP hP',
      localOperatorDualCLM (G := ℝ) P hP = localOperatorDualCLM (G := ℝ) P' hP' := by
    intro P P' e hP hP'; subst e; rfl
  have h2 := hc _ _ h.symm (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq
      (ptDual_mem hC)) (TauCeti.apply_eq_zero_of_local_add
    (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (ptDual_mem hA))
    (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (ptDual_mem hA')))
  unfold pushD
  rw [h2, hl]
  rfl

theorem pushD_id {C : (x : M) → V₁ x →L[ℝ] V₁ x} (hC : SmoothHom n F₁ F₁ C)
    (hid : ∀ x v, C x v = v)
    (T : BundleTest 𝓘(ℝ, CoordinateSpace n) (F₁ →L[ℝ] ℝ)
      (fun x ↦ V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) →L_c[ℝ] ℝ)
    : pushD hC T = T := by
  ext ψ
  unfold pushD
  rw [localOperatorDualCLM_apply]
  congr 1
  ext x
  rw [localOperatorCLM_apply]
  simp [hid]

/-- Local Sobolev regularity of a distribution on a direct-sum bundle, read on the summands
(abstract direct sum: smooth maps `p_k`, `i_k` with `i₁ p₁ + i₂ p₂ = id`). -/
theorem isLocallySobolevAt_iff_pushD
    {p₁ : (x : M) → V₃ x →L[ℝ] V₁ x} {p₂ : (x : M) → V₃ x →L[ℝ] V₂ x}
    {i₁ : (x : M) → V₁ x →L[ℝ] V₃ x} {i₂ : (x : M) → V₂ x →L[ℝ] V₃ x}
    (hp₁ : SmoothHom n F₃ F₁ p₁) (hp₂ : SmoothHom n F₃ F₂ p₂)
    (hi₁ : SmoothHom n F₁ F₃ i₁) (hi₂ : SmoothHom n F₂ F₃ i₂)
    (hid : ∀ x v, i₁ x (p₁ x v) + i₂ x (p₂ x v) = v)
    (T : BundleTest 𝓘(ℝ, CoordinateSpace n) (F₃ →L[ℝ] ℝ)
      (fun x ↦ V₃ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) →L_c[ℝ] ℝ) (s : ℝ) (x : M) :
    IsLocallySobolevAt s T x ↔
      IsLocallySobolevAt s (pushD hp₁ T) x ∧ IsLocallySobolevAt s (pushD hp₂ T) x := by
  refine ⟨fun h => ⟨isLocallySobolevAt_pushD hp₁ h, isLocallySobolevAt_pushD hp₂ h⟩, fun h => ?_⟩
  have hc₁ : SmoothHom n F₃ F₃ (fun x => (i₁ x).comp (p₁ x)) :=
    smoothHom_of_forall _ fun u hu => hi₁.apply_mem (hp₁.apply_mem hu)
  have hc₂ : SmoothHom n F₃ F₃ (fun x => (i₂ x).comp (p₂ x)) :=
    smoothHom_of_forall _ fun u hu => hi₂.apply_mem (hp₂.apply_mem hu)
  have hI : SmoothHom n F₃ F₃ (fun x => ContinuousLinearMap.id ℝ (V₃ x)) :=
    smoothHom_of_forall _ fun u hu => hu
  have e := pushD_add hc₁ hc₂ hI (fun x v => hid x v) T
  rw [pushD_id hI (fun _ _ => rfl)] at e
  rw [← pushD_comp hp₁ hi₁ hc₁ (fun _ _ => rfl)] at e
  rw [← pushD_comp hp₂ hi₂ hc₂ (fun _ _ => rfl)] at e
  rw [e]
  exact (isLocallySobolevAt_pushD hi₁ h.1).add (isLocallySobolevAt_pushD hi₂ h.2)


/-- **Direct sums, global form.** `T` is `Hˢ` for a partition of `V₃` iff its two components are
`Hˢ` for partitions of `V₁`, `V₂`. -/
theorem memSobolev_iff_pushD {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    {p₁ : (x : M) → V₃ x →L[ℝ] V₁ x} {p₂ : (x : M) → V₃ x →L[ℝ] V₂ x}
    {i₁ : (x : M) → V₁ x →L[ℝ] V₃ x} {i₂ : (x : M) → V₂ x →L[ℝ] V₃ x}
    (hp₁ : SmoothHom n F₃ F₁ p₁) (hp₂ : SmoothHom n F₃ F₂ p₂)
    (hi₁ : SmoothHom n F₁ F₃ i₁) (hi₂ : SmoothHom n F₂ F₃ i₂)
    (hid : ∀ x v, i₁ x (p₁ x v) + i₂ x (p₂ x v) = v)
    (A₃ : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F₃ →L[ℝ] ℝ)
      (fun x ↦ V₃ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    (A₁ : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (F₁ →L[ℝ] ℝ)
      (fun x ↦ V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    (A₂ : SquareChartPartition μ 𝓘(ℝ, CoordinateSpace n) (F₂ →L[ℝ] ℝ)
      (fun x ↦ V₂ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    (T : BundleTest 𝓘(ℝ, CoordinateSpace n) (F₃ →L[ℝ] ℝ)
      (fun x ↦ V₃ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) →L_c[ℝ] ℝ) (s : ℝ) :
    A₃.MemSobolev s T ↔ A₁.MemSobolev s (pushD hp₁ T) ∧ A₂.MemSobolev s (pushD hp₂ T) := by
  rw [A₃.memSobolev_iff_forall_isLocallySobolevAt, A₁.memSobolev_iff_forall_isLocallySobolevAt,
    A₂.memSobolev_iff_forall_isLocallySobolevAt, ← forall_and]
  exact forall_congr' fun x => isLocallySobolevAt_iff_pushD hp₁ hp₂ hi₁ hi₂ hid T s x

end SolvSymbSq
end Existence
end EinsteinSmallDiameter
