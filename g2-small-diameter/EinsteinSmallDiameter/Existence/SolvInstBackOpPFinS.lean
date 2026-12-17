import EinsteinSmallDiameter.Existence.SolvInstBackOpPFin
import EinsteinSmallDiameter.Existence.SolvInstBackOpPSmall

/-!
# Backward operators, Dirac pair: local regularity and `DiracReg` for general `s`

Copy of `SolvInstBackOpPFin.lean` for `𝔻⁽ˢ⁾`, with the injectivity of the stacked manifold symbol as hypothesis `hI`
(supplied for small torsion by `diracS_hinj`).
-/

open scoped Manifold ContDiff Distributions CompactConvergenceCLM
open Bundle TauCeti TauCeti.BundleTest

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace SolvOpsAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

variable (D : G2Datum) (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7))

set_option maxHeartbeats 800000 in
/-- **Local regularity of the pair system `(𝔻, d*)`** (`s = 0`). -/
theorem dirac_localReg_s (s : ℝ)
    (hI : ∀ (x : D.M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] ℝ), ξ ≠ 0 →
      ∀ (V : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x) (u : FormBundle D.toSevenManifold 0 x),
      diracL D s x (dSymb D 3 x ξ (intL D D.ψ x V)) +
        diracL D s x (dSymb D 3 x ξ (scalL D x u)) = 0 →
      negStarL70 D x (dSymb D 6 x ξ (starL16 D x (flatL D x V))) = 0 → V = 0 ∧ u = 0)
    {TA : BundleTest 𝓘(ℝ, CoordinateSpace 7) (CoordinateSpace 7 →L[ℝ] ℝ)
      (fun x : D.M => TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ]
        DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x) →L_c[ℝ] ℝ}
    {TB : BundleTest 𝓘(ℝ, CoordinateSpace 7) (FormFibre 0 →L[ℝ] ℝ)
      (fun x : D.M => FormBundle D.toSevenManifold 0 x →L[ℝ]
        DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x) →L_c[ℝ] ℝ}
    {x : D.M} {t : ℝ}
    (k₁ : IsLocallySobolevAt t (localOperatorDualCLM (explT_diracVec D o s).P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (explT_diracVec D o s).mem) TA +
      localOperatorDualCLM (explT_diracFun D o s).P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (explT_diracFun D o s).mem) TB) x)
    (k₂ : IsLocallySobolevAt t (localOperatorDualCLM (explT_dstar D o).P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (explT_dstar D o).mem) TA) x) :
    IsLocallySobolevAt (t + 1) TA x ∧ IsLocallySobolevAt (t + 1) TB x := by
  obtain ⟨Sh, hSh, hShf⟩ := smoothHom_inverse (smoothHom_flatL D) (flatL_bijective D)
  have hSh' : ∀ x v, Sh x (flatL D x v) = v := fun x v =>
    (flatL_bijective D x).1 (by rw [hShf])
  obtain ⟨Ji1, hJi1s, hJi1⟩ := jInv_ex D o (a := 1) (b := 6) (by norm_num)
  obtain ⟨Ji0, hJi0s, hJi0⟩ := jInv_ex D o (a := 0) (b := 7) (by norm_num)
  obtain ⟨JA, JiA, hJA, hJiA, hJAi⟩ := pairPullbackJ (smoothHom_flatL D) hSh hShf hSh'
    (jMap_smooth D o (a := 1) (b := 6) (by norm_num)) hJi1s hJi1
  have hψ : TauCeti.IsSmoothForm 𝓘₇ ∞ D.ψ := sdo_ψ_smooth D
  have hint := smoothHom_intL D D.ψ hψ
  have hscal := smoothHom_form (scalL D) (isSmoothForm_scalL D)
  have hstar := smoothHom_form (starL16 D) (isSmoothForm_starL16 D)
  have hneg := smoothHom_form (negStarL70 D) (isSmoothForm_negStarL70 D)
  have hdir := smoothHom_diracL D s
  have hfs := pairAbs_comp (smoothHom_flatL D) hstar
  have hQA := comp_mem_differentialOperators (ptSec_mem hdir)
    (comp_mem_differentialOperators (dSec_mem D.toSevenManifold 3) (ptSec_mem hint))
  have hQB := comp_mem_differentialOperators (ptSec_mem hdir)
    (comp_mem_differentialOperators (dSec_mem D.toSevenManifold 3) (ptSec_mem hscal))
  have hQC := comp_mem_differentialOperators (ptSec_mem hneg)
    (comp_mem_differentialOperators (dSec_mem D.toSevenManifold 6) (ptSec_mem hfs))
  have hsA : ∀ (x : D.M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] ℝ),
      sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace 7) BoundarylessManifold.isInteriorPoint
        ⟨ptSec hdir ∘ₗ dSec D.toSevenManifold 3 ∘ₗ ptSec hint, hQA⟩ ξ =
      (explT_diracVec D o s).symb x ξ := by
    intro x ξ
    rw [symbol_ptSec_conj (n := 7) (dSec_mem D.toSevenManifold 3) hint hdir hQA x ξ]
    ext v
    rw [explT_diracVec_symb]
    rfl
  have hsB : ∀ (x : D.M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] ℝ),
      sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace 7) BoundarylessManifold.isInteriorPoint
        ⟨ptSec hdir ∘ₗ dSec D.toSevenManifold 3 ∘ₗ ptSec hscal, hQB⟩ ξ =
      (explT_diracFun D o s).symb x ξ := by
    intro x ξ
    rw [symbol_ptSec_conj (n := 7) (dSec_mem D.toSevenManifold 3) hscal hdir hQB x ξ]
    ext v
    rw [explT_diracFun_symb]
    rfl
  have hsC : ∀ (x : D.M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] ℝ),
      sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace 7) BoundarylessManifold.isInteriorPoint
        ⟨ptSec hneg ∘ₗ dSec D.toSevenManifold 6 ∘ₗ ptSec hfs, hQC⟩ ξ =
      (explT_dstar D o).symb x ξ := by
    intro x ξ
    rw [symbol_ptSec_conj (n := 7) (dSec_mem D.toSevenManifold 6) hfs hneg hQC x ξ]
    ext v
    rw [explT_dstar_symb]
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
  refine backSqPair_abs (n := 7) (by norm_num) prodHom_fst prodHom_snd prodHom_inl prodHom_inr
    (fun x v => rfl) (fun x v => rfl) (fun x v => rfl) (fun x v => rfl)
    (fun x v => Prod.ext (by simp) (by simp))
    (explT_diracVec D o s) (explT_diracFun D o s) (explT_dstar D o)
    (ptSec hdir ∘ₗ dSec D.toSevenManifold 3 ∘ₗ ptSec hint)
    (ptSec hdir ∘ₗ dSec D.toSevenManifold 3 ∘ₗ ptSec hscal)
    (ptSec hneg ∘ₗ dSec D.toSevenManifold 6 ∘ₗ ptSec hfs) hQA hQB hQC hsA hsB hsC
    (jMap D o (a := 1) (b := 6) (by norm_num)) (jMap D o (a := 0) (b := 7) (by norm_num))
    (jMap_smooth D o _) (jMap_smooth D o _) hJA (jMap_smooth D o (a := 0) (b := 7) (by norm_num))
    hJiA hJi0s hJAi hJi0 (jRho D o) (jRho_ne_zero D o)
    (fun x a => jMap_self D o _ x a) (fun x a => jMap_self D o _ x a) (finite_diracSum D o) ?_ k₁ k₂
  intro x ξ hξ a b h1 h2
  rw [explT_diracVec_symb, explT_diracFun_symb] at h1
  rw [explT_dstar_symb] at h2
  exact hI x ξ hξ a b h1 h2

set_option maxHeartbeats 800000 in
/-- **`diracReg_zero`, unfolded** (`DiracReg O 0` with `RegF`, `RegV` unfolded). -/
theorem diracReg_main_s (D : G2Datum) (O : SolvOps D) (s : ℝ)
    (hI : ∀ (x : D.M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] ℝ), ξ ≠ 0 →
      ∀ (V : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x) (u : FormBundle D.toSevenManifold 0 x),
      diracL D s x (dSymb D 3 x ξ (intL D D.ψ x V)) +
        diracL D s x (dSymb D 3 x ξ (scalL D x u)) = 0 →
      negStarL70 D x (dSymb D 6 x ξ (starL16 D x (flatL D x V))) = 0 → V = 0 ∧ u = 0) (k : ℕ)
    (v : HVF D.toSevenManifold 1 × HF D.toSevenManifold 0 1)
    (h₁ : ∃ (h : (0 : ℝ) ≤ k) (u' : HF D.toSevenManifold 1 (k : ℝ)),
      (formSCP D.toSevenManifold 1).inclusion h u' = (O.dirac s v).1)
    (h₂ : ∃ (h : (0 : ℝ) ≤ k) (u' : HF D.toSevenManifold 0 (k : ℝ)),
      (formSCP D.toSevenManifold 0).inclusion h u' = (O.dirac s v).2) :
    (∃ (h : (1 : ℝ) ≤ (k : ℝ) + 1) (V' : HVF D.toSevenManifold ((k : ℝ) + 1)),
      (vecSCP D.toSevenManifold).inclusion h V' = v.1) ∧
    (∃ (h : (1 : ℝ) ≤ (k : ℝ) + 1) (u' : HF D.toSevenManifold 0 ((k : ℝ) + 1)),
      (formSCP D.toSevenManifold 0).inclusion h u' = v.2) := by
  obtain ⟨o, -⟩ := Assembly.exists_orientation D.φ D.smooth D.positive
  have m : ∀ {b : ℕ} (u : HF D.toSevenManifold b 0)
      (hu : ∃ (h : (0 : ℝ) ≤ k) (u' : HF D.toSevenManifold b (k : ℝ)),
        (formSCP D.toSevenManifold b).inclusion h u' = u),
      (formSCP D.toSevenManifold b).MemSobolev (k : ℝ) ((formSCP D.toSevenManifold b).toDistribution 0 u) := by
    intro b u ⟨h, u', hu'⟩
    rw [← hu', (formSCP D.toSevenManifold b).toDistribution_inclusion]
    exact (formSCP D.toSevenManifold b).memSobolev_toDistribution _ u'
  obtain ⟨d₁, d₂⟩ := dirac_dist_eq D o O s v
  have g₁ := m _ h₁
  have g₂ := m _ h₂
  rw [d₁] at g₁
  rw [d₂] at g₂
  have hloc : ∀ x : D.M, IsLocallySobolevAt ((k : ℝ) + 1)
      ((vecSCP D.toSevenManifold).toDistribution 1 v.1) x ∧
      IsLocallySobolevAt ((k : ℝ) + 1) ((formSCP D.toSevenManifold 0).toDistribution 1 v.2) x := fun x =>
    dirac_localReg_s D o s hI
      (((formSCP D.toSevenManifold 1).memSobolev_iff_forall_isLocallySobolevAt.1 g₁) x)
      (((formSCP D.toSevenManifold 0).memSobolev_iff_forall_isLocallySobolevAt.1 g₂) x)
  have hmV : (vecSCP D.toSevenManifold).MemSobolev ((k : ℝ) + 1)
      ((vecSCP D.toSevenManifold).toDistribution 1 v.1) :=
    (vecSCP D.toSevenManifold).memSobolev_iff_forall_isLocallySobolevAt.2 fun x => (hloc x).1
  have hmU : (formSCP D.toSevenManifold 0).MemSobolev ((k : ℝ) + 1)
      ((formSCP D.toSevenManifold 0).toDistribution 1 v.2) :=
    (formSCP D.toSevenManifold 0).memSobolev_iff_forall_isLocallySobolevAt.2 fun x => (hloc x).2
  refine ⟨⟨by linarith, (vecSCP D.toSevenManifold).ofMemSobolev _ hmV, ?_⟩,
    ⟨by linarith, (formSCP D.toSevenManifold 0).ofMemSobolev _ hmU, ?_⟩⟩
  · apply (vecSCP D.toSevenManifold).toDistribution_injective 1
    rw [(vecSCP D.toSevenManifold).toDistribution_inclusion,
      (vecSCP D.toSevenManifold).toDistribution_ofMemSobolev _ hmV]
  · apply (formSCP D.toSevenManifold 0).toDistribution_injective 1
    rw [(formSCP D.toSevenManifold 0).toDistribution_inclusion,
      (formSCP D.toSevenManifold 0).toDistribution_ofMemSobolev _ hmU]

/-- **`exists_c_diracReg`, unfolded.** -/
theorem diracReg_small_main : ∃ c : ℝ, 0 < c ∧ ∀ (D : G2Datum) (O : SolvOps D),
    (∀ x : D.M, formNorm (D.φ x) (D.T₁ x) ≤ c * |D.τ₀|) → ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 →
    ∀ (k : ℕ) (v : HVF D.toSevenManifold 1 × HF D.toSevenManifold 0 1),
    (∃ (h : (0 : ℝ) ≤ k) (u' : HF D.toSevenManifold 1 (k : ℝ)),
      (formSCP D.toSevenManifold 1).inclusion h u' = (O.dirac s v).1) →
    (∃ (h : (0 : ℝ) ≤ k) (u' : HF D.toSevenManifold 0 (k : ℝ)),
      (formSCP D.toSevenManifold 0).inclusion h u' = (O.dirac s v).2) →
    (∃ (h : (1 : ℝ) ≤ (k : ℝ) + 1) (V' : HVF D.toSevenManifold ((k : ℝ) + 1)),
      (vecSCP D.toSevenManifold).inclusion h V' = v.1) ∧
    (∃ (h : (1 : ℝ) ≤ (k : ℝ) + 1) (u' : HF D.toSevenManifold 0 ((k : ℝ) + 1)),
      (formSCP D.toSevenManifold 0).inclusion h u' = v.2) := by
  obtain ⟨c, hc, hI⟩ := diracS_hinj
  exact ⟨c, hc, fun D O hS s hs k v h₁ h₂ =>
    diracReg_main_s D O s (fun x ξ hξ V u h1 h2 => hI D x s hs (hS x) ξ hξ V u h1 h2) k v h₁ h₂⟩

end SolvOpsAux
end Existence
end EinsteinSmallDiameter
