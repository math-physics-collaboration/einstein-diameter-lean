import EinsteinSmallDiameter.Existence.SolvInstDiracFredAux1
import EinsteinSmallDiameter.Existence.SolvInstStepsSplitRegW
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Rellich.BesselPotential

/-!
# `isFredholm_dirac`, auxiliary file 2: `Q_s = (𝔻⁽ˢ⁾, d*)` is Fredholm from Gårding and adjoint regularity

`DiracFred.fred_main`: for `O : SolvOps D` and `s` with `DiracGard O s` and `DiracAdjReg D s`,
`(O.dirac s).IsFredholm`.  Transport to the Hilbert space `WithLp 2 (L²_φ(Λ¹) × L²_φ(Λ⁰))`
(`eT`), then `fred_of_gard_reg` with `K = C • inclDirac` (Rellich) and `J` the inclusion
`H¹ × H¹ → L² × L²` (Rellich, injective).  The annihilator of the range consists of weak
solutions of the formal adjoint (`h = 0`), which are `H¹` by `DiracAdjReg`.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace DiracFred

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

variable {D : G2Datum} (O : SolvOps D)

/-- The transport `HF 1 0 × HF 0 0 ≃ L²_φ(Λ¹) ×₂ L²_φ(Λ⁰)`. -/
noncomputable def eT (D : G2Datum) :
    (HF D.toSevenManifold 1 0 × HF D.toSevenManifold 0 0) ≃L[ℝ] WithLp 2 (L2F D 1 × L2F D 0) :=
  ((toL2 D 1).prodCongr (toL2 D 0)).trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm

theorem eT_apply (a : HF D.toSevenManifold 1 0) (b : HF D.toSevenManifold 0 0) :
    eT D (a, b) = (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm (toL2 D 1 a, toL2 D 0 b) := rfl

/-- The compact injection `J : H¹(Λ¹) × H¹(Λ⁰) → L² × L²`. -/
noncomputable def JJ (D : G2Datum) :
    (HF D.toSevenManifold 1 1 × HF D.toSevenManifold 0 1) →L[ℝ] WithLp 2 (L2F D 1 × L2F D 0) :=
  (eT D).toContinuousLinearMap.comp
    (((formSCP D.toSevenManifold 1).inclusion (by norm_num : (0 : ℝ) ≤ 1)).prodMap
      ((formSCP D.toSevenManifold 0).inclusion (by norm_num : (0 : ℝ) ≤ 1)))

theorem JJ_injective : Function.Injective (JJ D) := by
  intro a b h
  have h' := (eT D).injective h
  have h1 := congrArg Prod.fst h'
  have h2 := congrArg Prod.snd h'
  refine Prod.ext ?_ ?_
  · exact (formSCP D.toSevenManifold 1).inclusion_injective (by norm_num : (0 : ℝ) ≤ 1) h1
  · exact (formSCP D.toSevenManifold 0).inclusion_injective (by norm_num : (0 : ℝ) ≤ 1) h2

theorem JJ_compact : IsCompactOperator (JJ D) := by
  have h1 : IsCompactOperator
      ((formSCP D.toSevenManifold 1).inclusion (by norm_num : (0 : ℝ) ≤ 1)) :=
    (formSCP D.toSevenManifold 1).isCompactOperator_inclusion (by norm_num)
  have h0 : IsCompactOperator
      ((formSCP D.toSevenManifold 0).inclusion (by norm_num : (0 : ℝ) ≤ 1)) :=
    (formSCP D.toSevenManifold 0).isCompactOperator_inclusion (by norm_num)
  have hp : IsCompactOperator (fun y : HF D.toSevenManifold 1 1 × HF D.toSevenManifold 0 1 =>
      (((formSCP D.toSevenManifold 1).inclusion (by norm_num : (0 : ℝ) ≤ 1)) y.1,
       ((formSCP D.toSevenManifold 0).inclusion (by norm_num : (0 : ℝ) ≤ 1)) y.2)) :=
    compact_prod (h1.comp_clm (ContinuousLinearMap.fst ℝ _ _))
      (h0.comp_clm (ContinuousLinearMap.snd ℝ _ _))
  exact hp.clm_comp (eT D).toContinuousLinearMap

theorem inclDirac_compact : IsCompactOperator (inclDirac D.toSevenManifold) := by
  have hv : IsCompactOperator
      ((vecSCP D.toSevenManifold).inclusion (by norm_num : (0 : ℝ) ≤ 1)) :=
    (vecSCP D.toSevenManifold).isCompactOperator_inclusion (by norm_num)
  have h0 : IsCompactOperator
      ((formSCP D.toSevenManifold 0).inclusion (by norm_num : (0 : ℝ) ≤ 1)) :=
    (formSCP D.toSevenManifold 0).isCompactOperator_inclusion (by norm_num)
  exact compact_prod (hv.comp_clm (ContinuousLinearMap.fst ℝ _ _))
    (h0.comp_clm (ContinuousLinearMap.snd ℝ _ _))

/-- Smooth pairs: `Q_s` as an element of `L² × L²`. -/
theorem eT_dirac_sm (s : ℝ) (V : (x : D.M) → TangentSpace 𝓘₇ x) (u : D.M → ℝ)
    (hV : SmoothVF D.toSevenManifold V) (hu : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u) :
    eT D (O.dirac s (smV _ 1 V, smH _ 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u))) =
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm
        (smL D 1 (diracS D s V u),
          smL D 0 (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 D.φ (flatφ D.φ V)))) := by
  rw [O.dirac_sm s V u hV hu, eT_apply]

set_option maxHeartbeats 800000 in
/-- **`isFredholm_dirac` for one `s`.** -/
theorem fred_main (s : ℝ) (hG : DiracGard O s) (hA : DiracAdjReg D s) :
    (O.dirac s).IsFredholm := by
  obtain ⟨C, hC⟩ := hG
  set Q : (HVF D.toSevenManifold 1 × HF D.toSevenManifold 0 1) →L[ℝ]
      WithLp 2 (L2F D 1 × L2F D 0) := (eT D).toContinuousLinearMap.comp (O.dirac s) with hQ
  set n : ℝ := ‖(eT D).symm.toContinuousLinearMap‖ with hn
  have hbound : ∀ v, ‖v‖ ≤ (max C 0 * n) * ‖Q v‖ + ‖(max C 0 • inclDirac D.toSevenManifold) v‖ := by
    intro v
    have h1 : ‖O.dirac s v‖ ≤ n * ‖Q v‖ := by
      have := (eT D).symm.toContinuousLinearMap.le_opNorm (Q v)
      have e : (eT D).symm (Q v) = O.dirac s v := (eT D).symm_apply_apply _
      simp only [ContinuousLinearEquiv.coe_coe] at this
      rw [e] at this
      exact this
    have h2 : ‖(max C 0 • inclDirac D.toSevenManifold) v‖ =
        max C 0 * ‖inclDirac D.toSevenManifold v‖ := by
      rw [smul_apply, norm_smul, Real.norm_of_nonneg (le_max_right _ _)]
    rw [h2]
    calc ‖v‖ ≤ C * (‖O.dirac s v‖ + ‖inclDirac D.toSevenManifold v‖) := hC v
      _ ≤ max C 0 * (‖O.dirac s v‖ + ‖inclDirac D.toSevenManifold v‖) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max C 0 * (n * ‖Q v‖ + ‖inclDirac D.toSevenManifold v‖) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _)
      _ = _ := by ring
  have hQF : Q.IsFredholm := by
    refine DiracFred.fred_of_gard_reg Q (max C 0 • inclDirac D.toSevenManifold)
      ((inclDirac_compact (D := D)).smul (max C 0)) _ hbound (JJ D) JJ_injective JJ_compact ?_
    intro w hw
    set z := (eT D).symm w with hz
    have hwz : eT D z = w := (eT D).apply_symm_apply w
    have hreg := hA z 0 (by
      intro V u hV hu
      have hperp := (Submodule.mem_orthogonal' _ _).1 hw (Q (smV _ 1 V,
        smH _ 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u))) ⟨_, rfl⟩
      have e1 : Q (smV _ 1 V, smH _ 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u)) =
          (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm
            (smL D 1 (diracS D s V u),
              smL D 0 (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 D.φ (flatφ D.φ V)))) :=
        eT_dirac_sm O s V u hV hu
      have hwz' : w = (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm
          (toL2 D 1 z.1, toL2 D 0 z.2) := hwz.symm
      rw [e1, hwz'] at hperp
      simp only [WithLp.prodContinuousLinearEquiv_symm_apply, WithLp.prod_inner_apply] at hperp
      simp only [Prod.fst_zero, Prod.snd_zero, map_zero, inner_zero_left, add_zero]
      exact hperp)
    obtain ⟨⟨h1, z1, hz1⟩, ⟨h2, z2, hz2⟩⟩ := hreg
    refine ⟨(z1, z2), ?_⟩
    rw [← hwz]
    show eT D (((formSCP D.toSevenManifold 1).inclusion (by norm_num : (0 : ℝ) ≤ 1)) z1,
      ((formSCP D.toSevenManifold 0).inclusion (by norm_num : (0 : ℝ) ≤ 1)) z2) = _
    rw [hz1, hz2]
  have : (O.dirac s) = (eT D).symm.toContinuousLinearMap.comp Q := by
    ext v <;> simp [hQ]
  rw [this]
  exact hQF.equiv_comp _

/-- **`isFredholm_dirac`** (the lemma statement, from `exists_c_diracGard` and `exists_c_diracAdjReg`). -/
theorem isFredholm_dirac_aux : ∃ c > 0, ∀ (D : G2Datum) (O : SolvOps D), SmallT D c →
    ∀ s ∈ Icc (0 : ℝ) 1, (O.dirac s).IsFredholm := by
  obtain ⟨c1, hc1, h1⟩ := exists_c_diracGard
  obtain ⟨c2, hc2, h2⟩ := exists_c_diracAdjReg
  refine ⟨min c1 c2, lt_min hc1 hc2, fun D O hS s hs => ?_⟩
  exact fred_main O s (h1 D O (hS.mono (min_le_left _ _)) s hs)
    (h2 D (hS.mono (min_le_right _ _)) s hs)

end DiracFred
end Existence
end EinsteinSmallDiameter
