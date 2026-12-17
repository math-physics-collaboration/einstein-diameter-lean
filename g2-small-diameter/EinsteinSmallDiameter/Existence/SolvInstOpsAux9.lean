import EinsteinSmallDiameter.Existence.SolvInstOpsAux8

/-!
# WP-S6: derivation of `solvOps_dirac`

`𝔻⁽ˢ⁾(V,u) = (1-s) 𝔻(V,u) + s τ₀⁻¹B_φ(μ(V,u); 0)/vol` with `𝔻(V,u) = P₁ μ(V,u)` and
`τ₀⁻¹B_φ(μ;0)/vol = B₁ μ`, where `P₁ = pt(sdoRatB44 φ ψ)` and `B₁ = sdoB1`; the second component
`d*V♭` is `solvOps_dstar_derived` (`SolvInstOpsAux8.lean`). The dirac operator on `H¹ × H¹` is
`((1-s) T_{P₁} + s T_{B₁}) ∘ μ` paired with `d* ∘ fst`.
-/

open scoped Manifold ContDiff
open Bundle TauCeti

set_option warn.classDefReducibility false

namespace EinsteinSmallDiameter
namespace Existence
namespace SolvOpsAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

variable (D : G2Datum)

/-- `g ↦ topRatio(ι_Z ψ ∧ g)` as a bundle map `Λ⁴ → Λ¹` (the Dirac operator on the multiplier). -/
noncomputable def sdoP1 (x : D.M) :
    FormBundle D.toSevenManifold 4 x →L[ℝ] FormBundle D.toSevenManifold 1 x :=
  sdoRatB44 (D.φ x) (atPoint (k := 4) D.ψ x)

theorem sdoP1_smooth : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 4, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
    TauCeti.IsSmoothForm 𝓘₇ ∞
      (show TauCeti.RoughForm 𝓘₇ D.M ℝ 1 from fun x => sdoP1 D x (w x)) := by
  intro w hw
  exact sdo_isSmoothForm_basisForm sdoF44 sdoF44_add_Z sdoF44_smul_Z
    (fun w hw a b B Z => sdoF44_nat hw a b B Z) sdoF44_smooth D.φ D.ψ w
    D.smooth (sdo_ψ_smooth D) hw D.positive

theorem sdo_basis44 (x : D.M) (a b : Alt 4) :
    basisForm (fun Z => topRatio (D.φ x) (ContinuousAlternatingMap.wedge (a.curryLeft Z) b)) =
      sdoRatB44 (D.φ x) a b := (rat44_raw _ a b).symm

set_option maxRecDepth 200000 in
/-- `diracForm φ V u x = P₁ (μ x)`. -/
theorem sdoP1_eq (V : (x : D.M) → TangentSpace 𝓘₇ x) (u : D.M → ℝ) (x : D.M) :
    diracForm D.φ V u x = sdoP1 D x (atPoint (k := 4) (muGen D.φ V u) x) := by
  unfold diracForm
  simp only [sdo_basis44 D x]
  rfl

/-- `τ₀⁻¹ B_φ(f; 0)/vol = B₁ f`. -/
theorem sdoB1_zero_eq (f : TauCeti.RoughForm 𝓘₇ D.M ℝ 4) (x : D.M) :
    noetherForm D.φ D.τ₀ f 0 x = sdoB1 D x (f x) := by
  have h := sdo_noether_eq D f 0 x
  have h0 : sdoB2 D x ((0 : TauCeti.RoughForm 𝓘₇ D.M ℝ 5) x) = 0 := map_zero _
  rw [h0, add_zero] at h
  exact h

/-- `μ_φ(V,u)` is a smooth `4`-form for smooth `V`, `u`. -/
theorem sdo_muGen_smooth (V : (x : D.M) → TangentSpace 𝓘₇ x) (hV : SmoothVF D.toSevenManifold V)
    (u : D.M → ℝ) (hu : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u) :
    TauCeti.IsSmoothForm 𝓘₇ ∞ (muGen D.φ V u) := by
  have ha : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.RoughForm.interior V D.ψ) :=
    (sdo_ψ_smooth D).interior hV
  have hb : TauCeti.IsSmoothForm 𝓘₇ ∞ (fun y => u y • atPoint (k := 3) D.φ y) :=
    D.smooth.fun_smul hu
  exact isSmoothForm_mextDeriv' (D := D.toSevenManifold) (ha.add hb)

/-- `𝔻⁽ˢ⁾(V,u) = (1-s) P₁ μ + s B₁ μ` pointwise. -/
theorem sdo_diracS_eq (s : ℝ) (V : (x : D.M) → TangentSpace 𝓘₇ x) (u : D.M → ℝ) :
    diracS D s V u = fun x => (1 - s) • sdoP1 D x (atPoint (k := 4) (muGen D.φ V u) x) +
      s • sdoB1 D x (atPoint (k := 4) (muGen D.φ V u) x) := by
  funext x
  have e1 := sdoP1_eq D V u x
  have e2 := sdoB1_zero_eq D (muGen D.φ V u) x
  exact congrArg₂ (fun a b => (1 - s) • a + s • b) e1 e2

/-- `smH` of a combination of two smooth forms. -/
theorem smH_lin (D : SevenManifold) {k : ℕ} (s a b : ℝ) (u v : TauCeti.RoughForm 𝓘₇ D.M ℝ k)
    (hu : TauCeti.IsSmoothForm 𝓘₇ ∞ u) (hv : TauCeti.IsSmoothForm 𝓘₇ ∞ v) :
    smH D k s (fun x => a • u x + b • v x) = a • smH D k s u + b • smH D k s v := by
  have h1 := smH_add D s (fun x => a • u x) (fun x => b • v x) (hu.smul a) (hv.smul b)
  rw [smH_smul D s a u hu, smH_smul D s b v hv] at h1
  exact h1

/-- The statement of `solvOps_dirac`. -/
theorem solvOps_dirac_derived : ∃ dirac : ℝ → (HVF D.toSevenManifold 1 × HF D.toSevenManifold 0 1 →L[ℝ]
    HF D.toSevenManifold 1 0 × HF D.toSevenManifold 0 0),
    ∀ s V u, SmoothVF D.toSevenManifold V → ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u →
      dirac s (smV _ 1 V, smH _ 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u)) =
        (smH _ 1 0 (diracS D s V u),
          smH _ 0 0 (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 D.φ (flatφ D.φ V)))) := by
  obtain ⟨mu, hmu⟩ := solvOps_mu_derived D
  obtain ⟨ds, hds⟩ := solvOps_dstar_derived D
  have hw1 := isWeakOp_pt (smoothHom_form (sdoP1 D) (sdoP1_smooth D))
  have hw2 := isWeakOp_pt (smoothHom_form (sdoB1 D) (sdoB1_smooth D))
  obtain ⟨T1, hT1⟩ := exists_clm_form hw1 (s := 0) (s' := 0) (by norm_num)
  obtain ⟨T2, hT2⟩ := exists_clm_form hw2 (s := 0) (s' := 0) (by norm_num)
  refine ⟨fun s => (((1 - s) • T1 + s • T2).comp mu).prod (ds.comp (ContinuousLinearMap.fst ℝ _ _)),
    fun s V u hV hu => ?_⟩
  have hμ := sdo_muGen_smooth D V hV u hu
  show ((((1 - s) • T1 + s • T2).comp mu) (smV _ 1 V, smH _ 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u)),
      ds (smV _ 1 V)) = _
  rw [ContinuousLinearMap.comp_apply, hmu V u hV hu, hds V hV]
  refine Prod.ext ?_ rfl
  show (1 - s) • T1 (smH _ 4 0 (muGen D.φ V u)) + s • T2 (smH _ 4 0 (muGen D.φ V u)) = _
  rw [hT1 _ hμ, hT2 _ hμ, sdo_diracS_eq D s V u]
  exact (smH_lin D.toSevenManifold 0 (1 - s) s _ _ (sdoP1_smooth D _ hμ) (sdoB1_smooth D _ hμ)).symm

end SolvOpsAux
end Existence
end EinsteinSmallDiameter
