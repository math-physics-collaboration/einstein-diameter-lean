import EinsteinSmallDiameter.Existence.SolvInstDiracFredAux2
import EinsteinSmallDiameter.Existence.SolvInstDiracFredAux3
import EinsteinSmallDiameter.Existence.SolvInstDiracFredAux4
import EinsteinSmallDiameter.Existence.SolvInstStepsSplitDtAux1

/-!
# `index_nonneg_dirac1`, auxiliary file 5: the concrete data of the abstract reduction

`DiracIdx.Qc cc s = eTc ∘ O.dirac s` : `X = H¹(TM) × H¹ → H = L²_φ(Λ¹) ×₂ L²_φ(Λ⁰)` with the second
component rescaled by `cc` (`cc = -4`), `ι = JJ ∘ (♭ × id)`.  Proved here (all
hypotheses of `DiracFred.index_abs` but the symmetry of `S`): continuity of the path, Fredholmness,
Gårding for `Q 0` with a compact error, injectivity, compactness and dense range of `ι`, and
`hreg` (weak solutions of the adjoint equation lie in `range ι`, from `DiracAdjReg D 0`).
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace DiracIdx

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

open DiracFred

variable {D : G2Datum} (O : SolvOps D)

/-- Multiplication by `cc ≠ 0` on `L²_φ(Λ⁰)`. -/
noncomputable def scEq (D : G2Datum) (cc : ℝ) (hcc : cc ≠ 0) : L2F D 0 ≃L[ℝ] L2F D 0 :=
  { (cc • ContinuousLinearMap.id ℝ (L2F D 0) : L2F D 0 →L[ℝ] L2F D 0) with
    invFun := fun v => cc⁻¹ • v
    left_inv := fun v => by
      show cc⁻¹ • (cc • v) = v
      rw [smul_smul, inv_mul_cancel₀ hcc, one_smul]
    right_inv := fun v => by
      show cc • (cc⁻¹ • v) = v
      rw [smul_smul, mul_inv_cancel₀ hcc, one_smul]
    continuous_toFun := (cc • ContinuousLinearMap.id ℝ (L2F D 0)).continuous
    continuous_invFun := continuous_const_smul _ }

/-- `HF 1 0 × HF 0 0 ≃ L² ×₂ L²` with the second component multiplied by `cc`. -/
noncomputable def eTc (D : G2Datum) (cc : ℝ) (hcc : cc ≠ 0) :
    (HF D.toSevenManifold 1 0 × HF D.toSevenManifold 0 0) ≃L[ℝ] WithLp 2 (L2F D 1 × L2F D 0) :=
  ((toL2 D 1).prodCongr ((toL2 D 0).trans (scEq D cc hcc))).trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm

theorem eTc_apply (cc : ℝ) (hcc : cc ≠ 0) (a : HF D.toSevenManifold 1 0)
    (b : HF D.toSevenManifold 0 0) :
    eTc D cc hcc (a, b) = (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm
      (toL2 D 1 a, cc • toL2 D 0 b) := rfl

/-- The path `s ↦ eTc ∘ Q_s`. -/
noncomputable def Qc (cc : ℝ) (hcc : cc ≠ 0) (s : ℝ) :
    (HVF D.toSevenManifold 1 × HF D.toSevenManifold 0 1) →L[ℝ] WithLp 2 (L2F D 1 × L2F D 0) :=
  (eTc D cc hcc).toContinuousLinearMap.comp (O.dirac s)

theorem Qc_continuous (cc : ℝ) (hcc : cc ≠ 0) : Continuous (Qc O cc hcc) :=
  Continuous.clm_comp continuous_const (GrpC.continuous_dirac_aux O)

theorem Qc_fredholm (cc : ℝ) (hcc : cc ≠ 0) (s : ℝ) (h : (O.dirac s).IsFredholm) :
    (Qc O cc hcc s).IsFredholm := h.equiv_comp _

theorem Qc_index (cc : ℝ) (hcc : cc ≠ 0) (s : ℝ) :
    (Qc O cc hcc s).index = (O.dirac s).index := (O.dirac s).index_equiv_comp _

/-- Gårding for `Qc 0` with a compact error term. -/
theorem Qc_gard (cc : ℝ) (hcc : cc ≠ 0) (hG : DiracGard O 0) :
    ∃ (C : ℝ) (K0 : (HVF D.toSevenManifold 1 × HF D.toSevenManifold 0 1) →L[ℝ]
        (HVF D.toSevenManifold 0 × HF D.toSevenManifold 0 0)), IsCompactOperator K0 ∧
      ∀ x, ‖x‖ ≤ C * ‖Qc O cc hcc 0 x‖ + ‖K0 x‖ := by
  obtain ⟨C, hC⟩ := hG
  set n : ℝ := ‖(eTc D cc hcc).symm.toContinuousLinearMap‖ with hn
  refine ⟨max C 0 * n, max C 0 • inclDirac D.toSevenManifold,
    (inclDirac_compact (D := D)).smul (max C 0), fun v => ?_⟩
  have h1 : ‖O.dirac 0 v‖ ≤ n * ‖Qc O cc hcc 0 v‖ := by
    have := (eTc D cc hcc).symm.toContinuousLinearMap.le_opNorm (Qc O cc hcc 0 v)
    have e : (eTc D cc hcc).symm (Qc O cc hcc 0 v) = O.dirac 0 v :=
      (eTc D cc hcc).symm_apply_apply _
    simp only [ContinuousLinearEquiv.coe_coe] at this
    rw [e] at this
    exact this
  have h2 : ‖(max C 0 • inclDirac D.toSevenManifold) v‖ =
      max C 0 * ‖inclDirac D.toSevenManifold v‖ := by
    rw [smul_apply, norm_smul, Real.norm_of_nonneg (le_max_right _ _)]
  rw [h2]
  calc ‖v‖ ≤ C * (‖O.dirac 0 v‖ + ‖inclDirac D.toSevenManifold v‖) := hC v
    _ ≤ max C 0 * (‖O.dirac 0 v‖ + ‖inclDirac D.toSevenManifold v‖) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C 0 * (n * ‖Qc O cc hcc 0 v‖ + ‖inclDirac D.toSevenManifold v‖) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _)
    _ = _ := by ring

/-- The injection `ι : H¹(TM) × H¹ → L²_φ(Λ¹) ×₂ L²_φ(Λ⁰)`, `(V, u) ↦ (V♭, u)`. -/
noncomputable def iotaX (D : G2Datum) :
    (HVF D.toSevenManifold 1 × HF D.toSevenManifold 0 1) →L[ℝ] WithLp 2 (L2F D 1 × L2F D 0) :=
  (JJ D).comp ((flatCLM D 1).prodMap (ContinuousLinearMap.id ℝ (HF D.toSevenManifold 0 1)))

theorem iotaX_apply (x : HVF D.toSevenManifold 1 × HF D.toSevenManifold 0 1) :
    iotaX D x = (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm
      (toL2 D 1 ((formSCP D.toSevenManifold 1).inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (flatCLM D 1 x.1)),
        toL2 D 0 ((formSCP D.toSevenManifold 0).inclusion (by norm_num : (0 : ℝ) ≤ 1) x.2)) := rfl

theorem flatCLM_injective (s : ℝ) : Function.Injective (flatCLM D s) :=
  fun a b h => by
    have := congrArg (sharpCLM D s) h
    rwa [sharp_flat_apply, sharp_flat_apply] at this

theorem iotaX_injective : Function.Injective (iotaX D) := by
  intro a b h
  have h1 : JJ D (flatCLM D 1 a.1, a.2) = JJ D (flatCLM D 1 b.1, b.2) := h
  have h2 := JJ_injective h1
  have e1 : (flatCLM D 1 a.1, a.2).1 = (flatCLM D 1 b.1, b.2).1 := congrArg Prod.fst h2
  have e2 : (flatCLM D 1 a.1, a.2).2 = (flatCLM D 1 b.1, b.2).2 := congrArg Prod.snd h2
  exact Prod.ext (flatCLM_injective 1 e1) e2

theorem iotaX_compact : IsCompactOperator (iotaX D) :=
  JJ_compact.comp_clm _

theorem iotaX_sm (V : (x : D.M) → TangentSpace 𝓘₇ x) (u : D.M → ℝ)
    (hV : SmoothVF D.toSevenManifold V) (hu : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u) :
    iotaX D (smV _ 1 V, smH _ 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u)) =
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm
        (smL D 1 (flatφ D.φ V), smL D 0 (TauCeti.RoughForm.ofFunction 𝓘₇ u)) := by
  rw [iotaX_apply]
  have hχ : TauCeti.IsSmoothForm 𝓘₇ ∞ (flatφ D.φ V) := slv_isSmoothForm_flatφ D V hV
  have hu' : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.RoughForm.ofFunction 𝓘₇ u) :=
    (TauCeti.isSmoothForm_ofFunction_iff).2 hu
  simp only
  rw [flatCLM_sm D 1 V hV, smH_incl (by norm_num) _ hχ, smH_incl (by norm_num) _ hu']


/-- A continuous functional on `H⁰(Λᵏ)` vanishing on the image of `H¹` is zero (density of smooth forms). -/
theorem vanish_of_incl {k : ℕ} (ℓ : HF D.toSevenManifold k 0 →L[ℝ] ℝ)
    (h : ∀ a : HF D.toSevenManifold k 1,
      ℓ ((formSCP D.toSevenManifold k).inclusion (by norm_num : (0 : ℝ) ≤ 1) a) = 0) :
    ∀ z, ℓ z = 0 := by
  intro z
  have hcl : IsClosed {z : HF D.toSevenManifold k 0 | ℓ z = 0} :=
    isClosed_eq ℓ.continuous continuous_const
  refine (closure_minimal ?_ hcl) (smH_dense D.toSevenManifold k 0 z)
  rintro _ ⟨w, hw, rfl⟩
  have := h (smH _ k 1 w)
  rwa [smH_incl (by norm_num) w hw] at this

/-- `ι` has dense range (orthogonal complement zero). -/
theorem iotaX_dense (w : WithLp 2 (L2F D 1 × L2F D 0))
    (hw : ∀ x, ⟪w, iotaX D x⟫ = 0) : w = 0 := by
  set a₁ := (WithLp.prodContinuousLinearEquiv 2 ℝ _ _ w).1 with ha₁
  set a₂ := (WithLp.prodContinuousLinearEquiv 2 ℝ _ _ w).2 with ha₂
  have hin : ∀ (p : L2F D 1) (q : L2F D 0), ⟪w, (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm (p, q)⟫ =
      ⟪a₁, p⟫ + ⟪a₂, q⟫ := by
    intro p q
    simp only [WithLp.prodContinuousLinearEquiv_symm_apply, WithLp.prod_inner_apply]
    rfl
  have hl1 : ∀ z : HF D.toSevenManifold 1 0, ⟪a₁, toL2 D 1 z⟫ = 0 := by
    have := vanish_of_incl (D := D) (k := 1) ((innerSL ℝ a₁).comp (toL2 D 1 : _ →L[ℝ] L2F D 1))
      (fun a => by
        have h0 := hw (sharpCLM D 1 a, 0)
        rw [iotaX_apply, flat_sharp_apply, hin] at h0
        simpa using h0)
    intro z
    simpa using this z
  have hl2 : ∀ z : HF D.toSevenManifold 0 0, ⟪a₂, toL2 D 0 z⟫ = 0 := by
    have := vanish_of_incl (D := D) (k := 0) ((innerSL ℝ a₂).comp (toL2 D 0 : _ →L[ℝ] L2F D 0))
      (fun a => by
        have h0 := hw (0, a)
        rw [iotaX_apply, hin] at h0
        simpa using h0)
    intro z
    simpa using this z
  have e1 : a₁ = 0 := by
    have := hl1 ((toL2 D 1).symm a₁)
    rw [(toL2 D 1).apply_symm_apply] at this
    exact inner_self_eq_zero.mp this
  have e2 : a₂ = 0 := by
    have := hl2 ((toL2 D 0).symm a₂)
    rw [(toL2 D 0).apply_symm_apply] at this
    exact inner_self_eq_zero.mp this
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
  exact Prod.ext e1 e2

set_option maxHeartbeats 1600000 in
/-- Weak solutions of the adjoint equation of `Qc 0` lie in the range of `ι` (from `DiracAdjReg D 0`). -/
theorem iotaX_reg (cc : ℝ) (hcc : cc ≠ 0) (hA : DiracAdjReg D 0)
    (z h : WithLp 2 (L2F D 1 × L2F D 0))
    (H0 : ∀ x, ⟪z, Qc O cc hcc 0 x⟫ = ⟪h, iotaX D x⟫) : ∃ y, iotaX D y = z := by
  set z₁ := (WithLp.prodContinuousLinearEquiv 2 ℝ _ _ z).1 with hz₁
  set z₂ := (WithLp.prodContinuousLinearEquiv 2 ℝ _ _ z).2 with hz₂
  set h₁ := (WithLp.prodContinuousLinearEquiv 2 ℝ _ _ h).1 with hh₁
  set h₂ := (WithLp.prodContinuousLinearEquiv 2 ℝ _ _ h).2 with hh₂
  have hin : ∀ (w : WithLp 2 (L2F D 1 × L2F D 0)) (p : L2F D 1) (q : L2F D 0),
      ⟪w, (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm (p, q)⟫ =
      ⟪(WithLp.prodContinuousLinearEquiv 2 ℝ _ _ w).1, p⟫ +
        ⟪(WithLp.prodContinuousLinearEquiv 2 ℝ _ _ w).2, q⟫ := by
    intro w p q
    simp only [WithLp.prodContinuousLinearEquiv_symm_apply, WithLp.prod_inner_apply]
    rfl
  have hreg0 := hA ((toL2 D 1).symm z₁, (toL2 D 0).symm (cc • z₂))
    ((toL2 D 1).symm h₁, (toL2 D 0).symm h₂) (by
      intro V u hV hu
      have hx := H0 (smV _ 1 V, smH _ 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u))
      have hQ : Qc O cc hcc 0 (smV _ 1 V, smH _ 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u)) =
          (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm
            (smL D 1 (diracS D 0 V u), cc • smL D 0 (TauCeti.RoughForm.ofFunction 𝓘₇
              (codiff1 D.φ (flatφ D.φ V)))) := by
        show eTc D cc hcc (O.dirac 0 (smV _ 1 V, smH _ 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u))) = _
        rw [O.dirac_sm 0 V u hV hu, eTc_apply]
      rw [hQ, iotaX_sm V u hV hu, hin, hin] at hx
      simp only [ContinuousLinearEquiv.apply_symm_apply, real_inner_smul_left]
      simp only [real_inner_smul_right] at hx
      exact hx)
  obtain ⟨⟨_, a1, ha1⟩, ⟨_, a2, ha2⟩⟩ := hreg0
  refine ⟨(sharpCLM D 1 a1, cc⁻¹ • a2), ?_⟩
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
  rw [iotaX_apply]
  simp only [WithLp.prodContinuousLinearEquiv_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  refine Prod.ext ?_ ?_
  · show toL2 D 1 ((formSCP D.toSevenManifold 1).inclusion _ (flatCLM D 1 (sharpCLM D 1 a1))) = z₁
    rw [flat_sharp_apply, ha1]
    simp
  · show toL2 D 0 ((formSCP D.toSevenManifold 0).inclusion _ (cc⁻¹ • a2)) = z₂
    rw [map_smul, map_smul, ha2]
    simp [smul_smul, inv_mul_cancel₀ hcc]

/-- **The reduction of `index_nonneg_dirac1`.** Everything but the symmetry of `S = Q₀ - κ ∘ ι`
is proved: given `κ` with `⟪ιy, Q₀x - κιx⟫ = ⟪ιx, Q₀y - κιy⟫`, the index of `Q₁` is `≥ 0`. -/
theorem index_reduced (cc : ℝ) (hcc : cc ≠ 0)
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, (O.dirac s).IsFredholm) (hG : DiracGard O 0) (hA : DiracAdjReg D 0)
    (κ : WithLp 2 (L2F D 1 × L2F D 0) →L[ℝ] WithLp 2 (L2F D 1 × L2F D 0))
    (hsym : ∀ x y, ⟪iotaX D y, Qc O cc hcc 0 x - κ (iotaX D x)⟫ =
      ⟪iotaX D x, Qc O cc hcc 0 y - κ (iotaX D y)⟫) :
    0 ≤ (O.dirac 1).index := by
  obtain ⟨C, K0, hK0, hb⟩ := Qc_gard O cc hcc hG
  have := DiracFred.index_abs (Qc O cc hcc) (Qc_continuous O cc hcc).continuousOn
    (fun s hs => Qc_fredholm O cc hcc s (hF s hs)) (iotaX D) iotaX_injective iotaX_compact
    (fun w hw => iotaX_dense w hw) κ K0 hK0 C hb hsym
    (fun z h H0 => iotaX_reg O cc hcc hA z h H0)
  rwa [Qc_index] at this

end DiracIdx
end Existence
end EinsteinSmallDiameter
