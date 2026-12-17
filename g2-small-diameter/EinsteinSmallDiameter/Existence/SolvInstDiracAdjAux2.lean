import EinsteinSmallDiameter.Existence.SolvInstGGRegAux6
import EinsteinSmallDiameter.Existence.SolvInstBackOpPAbs
import EinsteinSmallDiameter.Existence.SolvInstDiracGardAux1

/-!
# `exists_c_diracAdjReg`, auxiliary file 2: the pairings on the pair bundles

`WuB = Λ¹ ×ᵇ Λ⁰` (the unknown `(z₁, z₂)`), `DomB = TM ×ᵇ Λ⁰` (domain of the primal Dirac pair).
`jWu`: the pairing `(a,b) ↦ ψ_a ∘ pr₁ + ψ_b ∘ pr₂` on `WuB` (with `ψ = psiL`), smooth and fibrewise bijective.
`jiDom`: the inverse of the pair pairing on `DomB` built from `gjInv`, `jInv`, smooth and fibrewise bijective.
-/

open scoped Manifold ContDiff Distributions CompactConvergenceCLM RealInnerProductSpace
open Bundle TauCeti TauCeti.BundleTest MeasureTheory

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace DiracAdj

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

open L2TAux SolvOpsAux GGR

section Generic
open SolvOpsAux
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

/-- The pairing on an abstract direct sum (explicit form of `pairSumJ`). -/
noncomputable def pairJ
    (pA : (x : M) → V₃ x →L[ℝ] V₁ x) (pB : (x : M) → V₃ x →L[ℝ] V₂ x)
    (JA : (x : M) → V₁ x →L[ℝ] (V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    (JB : (x : M) → V₂ x →L[ℝ] (V₂ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)) (x : M) :
    V₃ x →L[ℝ] (V₃ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) :=
  (ContinuousLinearMap.precomp (DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) (pA x)).comp
        ((JA x).comp (pA x)) +
      (ContinuousLinearMap.precomp (DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) (pB x)).comp
        ((JB x).comp (pB x))

theorem pairJ_apply
    (pA : (x : M) → V₃ x →L[ℝ] V₁ x) (pB : (x : M) → V₃ x →L[ℝ] V₂ x)
    (JA : (x : M) → V₁ x →L[ℝ] (V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    (JB : (x : M) → V₂ x →L[ℝ] (V₂ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)) (x : M)
    (v w : V₃ x) :
    pairJ pA pB JA JB x v w = JA x (pA x v) (pA x w) + JB x (pB x v) (pB x w) := rfl

theorem pairJ_smooth
    {pA : (x : M) → V₃ x →L[ℝ] V₁ x} {pB : (x : M) → V₃ x →L[ℝ] V₂ x}
    {JA : (x : M) → V₁ x →L[ℝ] (V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)}
    {JB : (x : M) → V₂ x →L[ℝ] (V₂ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)}
    (hpA : SmoothHom n F₃ F₁ pA) (hpB : SmoothHom n F₃ F₂ pB)
    (hJA : SmoothHom n F₁ (F₁ →L[ℝ] ℝ) JA) (hJB : SmoothHom n F₂ (F₂ →L[ℝ] ℝ) JB) :
    SmoothHom n F₃ (F₃ →L[ℝ] ℝ) (pairJ pA pB JA JB) := by
  refine smoothHom_of_forall _ fun u hu => ?_
  have h1 := hJA.apply_mem (hpA.apply_mem hu)
  have h2 := hJB.apply_mem (hpB.apply_mem hu)
  exact ContMDiff.add_section (hpA.contMDiff_precomp ⟨_, h1⟩) (hpB.contMDiff_precomp ⟨_, h2⟩)

/-- The inverse pairing on an abstract direct sum (explicit form of `pairSumJ`). -/
noncomputable def pairJi
    (iA : (x : M) → V₁ x →L[ℝ] V₃ x) (iB : (x : M) → V₂ x →L[ℝ] V₃ x)
    (JiA : (x : M) → (V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) →L[ℝ] V₁ x)
    (JiB : (x : M) → (V₂ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) →L[ℝ] V₂ x) (x : M) :
    (V₃ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) →L[ℝ] V₃ x :=
  (iA x).comp ((JiA x).comp
        (ContinuousLinearMap.precomp (DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) (iA x))) +
      (iB x).comp ((JiB x).comp
        (ContinuousLinearMap.precomp (DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) (iB x)))

theorem pairJi_apply
    (iA : (x : M) → V₁ x →L[ℝ] V₃ x) (iB : (x : M) → V₂ x →L[ℝ] V₃ x)
    (JiA : (x : M) → (V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) →L[ℝ] V₁ x)
    (JiB : (x : M) → (V₂ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) →L[ℝ] V₂ x) (x : M)
    (φ : V₃ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) :
    pairJi iA iB JiA JiB x φ = iA x (JiA x (φ.comp (iA x))) + iB x (JiB x (φ.comp (iB x))) := rfl

theorem pairJi_smooth
    {iA : (x : M) → V₁ x →L[ℝ] V₃ x} {iB : (x : M) → V₂ x →L[ℝ] V₃ x}
    {JiA : (x : M) → (V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) →L[ℝ] V₁ x}
    {JiB : (x : M) → (V₂ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) →L[ℝ] V₂ x}
    (hiA : SmoothHom n F₁ F₃ iA) (hiB : SmoothHom n F₂ F₃ iB)
    (hJiA : SmoothHom n (F₁ →L[ℝ] ℝ) F₁ JiA) (hJiB : SmoothHom n (F₂ →L[ℝ] ℝ) F₂ JiB) :
    SmoothHom n (F₃ →L[ℝ] ℝ) F₃ (pairJi iA iB JiA JiB) := by
  refine smoothHom_of_forall _ fun u hu => ?_
  have h1 := hiA.apply_mem (hJiA.apply_mem (hiA.contMDiff_precomp ⟨u, hu⟩))
  have h2 := hiB.apply_mem (hJiB.apply_mem (hiB.contMDiff_precomp ⟨u, hu⟩))
  exact ContMDiff.add_section h1 h2

end Generic

variable (D : G2Datum) (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7)) (c : ℝ)

/-- Unknown bundle `Λ¹ ×ᵇ Λ⁰`. -/
abbrev WuB : D.M → Type := FormBundle D.toSevenManifold 1 ×ᵇ FormBundle D.toSevenManifold 0

/-- Domain bundle `TM ×ᵇ Λ⁰`. -/
abbrev DomB : D.M → Type :=
  (fun x : D.M => TangentSpace 𝓘(ℝ, CoordinateSpace 7) x) ×ᵇ FormBundle D.toSevenManifold 0

/-- `psiL` is bijective (as `RegWA.psiL_bijective`, for `GGR.psiL`). -/
theorem psiL_bij (hc : c ≠ 0) {k : ℕ} (x : D.M) : Function.Bijective (psiL D o c (k := k) x) := by
  have hinj : Function.Injective (psiL D o c (k := k) x) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    obtain ⟨m, -, hm1, hm2⟩ := psiL_pos D o c (k := k) x u
    rw [hu, _root_.zero_apply] at hm2
    rcases smul_eq_zero.1 hm2.symm with h0 | h0
    · exact hm1 h0
    · exact absurd h0 (smul_ne_zero hc (nuC_volG_ne D o x))
  refine ⟨hinj, ?_⟩
  have := finite_test o x k
  exact surj_aux (V := FormBundle D.toSevenManifold k x) (W := TestBundle D.toSevenManifold k x)
    (psiL D o c x).toLinearMap hinj (finrank_test o x k).symm

/-- The pairing on `WuB`. -/
noncomputable def jWu (x : D.M) :
    (WuB D) x →L[ℝ] ((WuB D) x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x) :=
  pairJ (V₁ := FormBundle D.toSevenManifold 1) (V₂ := FormBundle D.toSevenManifold 0) (V₃ := WuB D)
    (fun x => ContinuousLinearMap.fst ℝ _ _) (fun x => ContinuousLinearMap.snd ℝ _ _)
    (fun x => psiL D o c (k := 1) x) (fun x => psiL D o c (k := 0) x) x

theorem jWu_apply (x : D.M) (a : FormBundle D.toSevenManifold 1 x) (b : FormBundle D.toSevenManifold 0 x)
    (a' : FormBundle D.toSevenManifold 1 x) (b' : FormBundle D.toSevenManifold 0 x) :
    jWu D o c x (a, b) (a', b') = psiL D o c (k := 1) x a a' + psiL D o c (k := 0) x b b' := rfl

theorem jWu_smooth :
    SmoothHom (V₁ := WuB D) (V₂ := fun x : D.M => WuB D x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x)
      7 (FormFibre 1 × FormFibre 0) ((FormFibre 1 × FormFibre 0) →L[ℝ] ℝ) (jWu D o c) :=
  pairJ_smooth (V₁ := FormBundle D.toSevenManifold 1) (V₂ := FormBundle D.toSevenManifold 0)
    prodHom_fst prodHom_snd (psiL_smooth D o c 1) (psiL_smooth D o c 0)

theorem jWu_bij (hc : c ≠ 0) (x : D.M) : Function.Bijective (jWu D o c x) := by
  have b1 := psiL_bij D o c hc (k := 1) x
  have b0 := psiL_bij D o c hc (k := 0) x
  constructor
  · rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ h
    have ha : psiL D o c (k := 1) x a = 0 := by
      refine ContinuousLinearMap.ext fun a' => ?_
      have := congrArg (fun T => T (a', 0)) h
      simpa [jWu_apply] using this
    have hb : psiL D o c (k := 0) x b = 0 := by
      refine ContinuousLinearMap.ext fun b' => ?_
      have := congrArg (fun T => T (0, b')) h
      simpa [jWu_apply] using this
    have ha' : a = 0 := b1.1 (by rw [ha, map_zero])
    have hb' : b = 0 := b0.1 (by rw [hb, map_zero])
    rw [ha', hb']; rfl
  · intro χ
    obtain ⟨a, ha⟩ := b1.2 (χ.comp (ContinuousLinearMap.inl ℝ _ _))
    obtain ⟨b, hb⟩ := b0.2 (χ.comp (ContinuousLinearMap.inr ℝ _ _))
    refine ⟨(a, b), ContinuousLinearMap.ext fun ⟨a', b'⟩ => ?_⟩
    rw [jWu_apply, ha, hb]
    simp only [ContinuousLinearMap.comp_apply]
    rw [← map_add]
    congr 1
    ext <;> simp


/-- Smooth right inverse of `gjMap`. -/
noncomputable def iV (x : D.M) : TestBundleV D.toSevenManifold x →L[ℝ] TangentSpace 𝓘(ℝ, CoordinateSpace 7) x :=
  (gjInv_ex D o).choose x

theorem iV_smooth :
    SmoothHom (V₁ := TestBundleV D.toSevenManifold)
      (V₂ := fun x : D.M => TangentSpace 𝓘(ℝ, CoordinateSpace 7) x) 7
      (CoordinateSpace 7 →L[ℝ] ℝ) (CoordinateSpace 7) (iV D o) :=
  (gjInv_ex D o).choose_spec.1

theorem iV_spec (x : D.M) (v : TestBundleV D.toSevenManifold x) : gjMap D o x (iV D o x v) = v :=
  (gjInv_ex D o).choose_spec.2 x v

/-- Smooth right inverse of `jMap` on `Λ⁰`. -/
noncomputable def i0 (x : D.M) : TestBundle D.toSevenManifold 0 x →L[ℝ] FormBundle D.toSevenManifold 0 x :=
  (jInv_ex D o (a := 0) (b := 7) (by norm_num)).choose x

theorem i0_smooth :
    SmoothHom (V₁ := TestBundle D.toSevenManifold 0) (V₂ := FormBundle D.toSevenManifold 0) 7
      (FormFibre 0 →L[ℝ] ℝ) (FormFibre 0) (i0 D o) :=
  (jInv_ex D o (a := 0) (b := 7) (by norm_num)).choose_spec.1

theorem i0_spec (x : D.M) (v : TestBundle D.toSevenManifold 0 x) :
    jMap D o (a := 0) (b := 7) (by norm_num) x (i0 D o x v) = v :=
  (jInv_ex D o (a := 0) (b := 7) (by norm_num)).choose_spec.2 x v

/-- The pairing on `DomB`. -/
noncomputable def jDom (x : D.M) :
    (DomB D) x →L[ℝ] ((DomB D) x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x) :=
  pairJ (V₁ := fun x : D.M => TangentSpace 𝓘(ℝ, CoordinateSpace 7) x)
    (V₂ := FormBundle D.toSevenManifold 0) (V₃ := DomB D)
    (fun x => ContinuousLinearMap.fst ℝ _ _) (fun x => ContinuousLinearMap.snd ℝ _ _)
    (fun x => gjMap D o x) (fun x => jMap D o (a := 0) (b := 7) (by norm_num) x) x

/-- The inverse pairing on `DomB`. -/
noncomputable def jiDom (x : D.M) :
    ((DomB D) x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x) →L[ℝ] (DomB D) x :=
  pairJi (V₁ := fun x : D.M => TangentSpace 𝓘(ℝ, CoordinateSpace 7) x)
    (V₂ := FormBundle D.toSevenManifold 0) (V₃ := DomB D)
    (fun x => ContinuousLinearMap.inl ℝ _ _) (fun x => ContinuousLinearMap.inr ℝ _ _)
    (iV D o) (i0 D o) x

theorem jiDom_apply (x : D.M) (φ : (DomB D) x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x) :
    jiDom D o x φ = (iV D o x (φ.comp (ContinuousLinearMap.inl ℝ _ _)),
      i0 D o x (φ.comp (ContinuousLinearMap.inr ℝ _ _))) := by
  rw [jiDom, pairJi_apply]
  ext <;> simp

theorem jiDom_smooth :
    SmoothHom (V₁ := fun x : D.M => (DomB D) x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x)
      (V₂ := DomB D) 7 ((CoordinateSpace 7 × FormFibre 0) →L[ℝ] ℝ) (CoordinateSpace 7 × FormFibre 0)
      (jiDom D o) :=
  pairJi_smooth (V₁ := fun x : D.M => TangentSpace 𝓘(ℝ, CoordinateSpace 7) x)
    (V₂ := FormBundle D.toSevenManifold 0) prodHom_inl prodHom_inr (iV_smooth D o) (i0_smooth D o)

theorem jDom_apply (x : D.M) (V : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x)
    (u : FormBundle D.toSevenManifold 0 x) (V' : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x)
    (u' : FormBundle D.toSevenManifold 0 x) :
    jDom D o x (V, u) (V', u') = gjMap D o x V V' +
      jMap D o (a := 0) (b := 7) (by norm_num) x u u' := rfl

theorem jDom_jiDom (x : D.M) (φ : (DomB D) x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x) :
    jDom D o x (jiDom D o x φ) = φ := by
  rw [jiDom_apply]
  refine ContinuousLinearMap.ext fun ⟨V', u'⟩ => ?_
  rw [jDom_apply, iV_spec, i0_spec]
  simp only [ContinuousLinearMap.comp_apply]
  rw [← map_add]
  congr 1
  ext <;> simp

theorem jDom_inj (x : D.M) : Function.Injective (jDom D o x) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨V, u⟩ h
  have ha : gjMap D o x V = 0 := by
    refine ContinuousLinearMap.ext fun a' => ?_
    have := congrArg (fun T => T (a', 0)) h
    simpa [jDom_apply] using this
  have hb : jMap D o (a := 0) (b := 7) (by norm_num) x u = 0 := by
    refine ContinuousLinearMap.ext fun b' => ?_
    have := congrArg (fun T => T (0, b')) h
    simpa [jDom_apply] using this
  have ha' : V = 0 := gjMap_injective D o x (by rw [ha, map_zero])
  have hb' : u = 0 := jMap_injective D o (a := 0) (b := 7) (by norm_num) x (by rw [hb, map_zero])
  rw [ha', hb']; rfl

theorem jiDom_bij (x : D.M) : Function.Bijective (jiDom D o x) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro φ h
    have := jDom_jiDom D o x φ
    rw [h, map_zero] at this
    exact this.symm
  · intro v
    refine ⟨jDom D o x v, jDom_inj D o x ?_⟩
    rw [jDom_jiDom]

end DiracAdj
end Existence
end EinsteinSmallDiameter
