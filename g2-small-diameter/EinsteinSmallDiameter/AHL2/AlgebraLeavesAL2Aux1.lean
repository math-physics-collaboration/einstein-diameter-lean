import EinsteinSmallDiameter.AHL2.GroupLeaves

/-!
# Lemma AL2: the contraction inequality `|⟨ι_X β, ι_W γ⟩| ≤ 2 |X| |W| |β| |γ|`

Proof through the exterior powers: with `x ∈ ⋀ⁿ⁺¹ V` and `ι_u` the contraction by `⟪u, ·⟫`,
the Koszul homotopy identity `u ∧ ι_u x + ι_u (u ∧ x) = |u|² x` and the adjointness
`⟪u ∧ a, b⟫ = ⟪a, ι_u b⟫` give `|ι_u x|² = |u|² |x|² − |u ∧ x|² ≤ |u|² |x|²` (sharp constant `1`).
The inner product of forms `TauCeti.alternatingFormInner` is by definition the inner product of the
representing elements of `⋀ᵏ V` (increasing-index normalisation), and the interior product of the
form of `x` is the form of `ι_u x` (`TauCeti.alternatingFormEquiv_koszulDifferential`).
-/

open scoped ContDiff Manifold RealInnerProductSpace
open Bundle

namespace EinsteinSmallDiameter.AHL2.AlgebraLeavesAL2Aux1

open EinsteinSmallDiameter.AHL2 EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel

local notation "𝓘₄" => 𝓘(ℝ, E4)

section Linear

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Contraction does not increase the norm** in the exterior powers: for `x ∈ ⋀ⁿ⁺¹ V`,
`|ι_u x|² ≤ |u|² |x|²`, where `ι_u` is the Koszul differential (contraction) of `⟪u, ·⟫`. -/
theorem norm_sq_koszul_le (u : V) (n : ℕ) (x : ⋀[ℝ]^(n + 1) V) :
    ‖TauCeti.koszulDifferential (innerₗ V u) n x‖ ^ 2 ≤ ‖u‖ ^ 2 * ‖x‖ ^ 2 := by
  set c := TauCeti.koszulDifferential (innerₗ V u) n x
  set w := TauCeti.ExteriorAlgebra.wedgeLeft u (n + 1) x
  have hadj1 := TauCeti.inner_wedgeLeft_eq_inner_koszulDifferential u n c x
  have hadj2 := TauCeti.inner_wedgeLeft_eq_inner_koszulDifferential u (n + 1) x w
  have hhom := LinearMap.congr_fun
    (TauCeti.wedgeLeft_comp_koszulDifferential_add (innerₗ V u) u n) x
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    innerₗ_apply_apply] at hhom
  have hc : ‖c‖ ^ 2 = ⟪TauCeti.ExteriorAlgebra.wedgeLeft u n c, x⟫ := by
    rw [hadj1, real_inner_self_eq_norm_sq]
  have hw : 0 ≤ ⟪TauCeti.koszulDifferential (innerₗ V u) (n + 1) w, x⟫ := by
    rw [real_inner_comm, ← hadj2]
    exact real_inner_self_nonneg
  have hsum : ⟪TauCeti.ExteriorAlgebra.wedgeLeft u n c, x⟫ +
      ⟪TauCeti.koszulDifferential (innerₗ V u) (n + 1) w, x⟫ = ‖u‖ ^ 2 * ‖x‖ ^ 2 := by
    rw [← inner_add_left, hhom, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
  linarith

/-- The interior product of a two-form by `u`, as a one-form, has `⟨ι_u β, ι_u β⟩ ≤ |u|² ⟨β, β⟩`
(the inner product of forms of Tau Ceti). -/
theorem alternatingFormInner_curryLeft_le (u : V) (β : V [⋀^Fin 2]→L[ℝ] ℝ) :
    TauCeti.alternatingFormInner V 1 (β.curryLeft u) (β.curryLeft u) ≤
      ‖u‖ ^ 2 * TauCeti.alternatingFormInner V 2 β β := by
  obtain ⟨x, rfl⟩ := (TauCeti.alternatingFormEquiv V 2).surjective β
  rw [← TauCeti.alternatingFormEquiv_koszulDifferential, TauCeti.alternatingFormInner_alternatingFormEquiv,
    TauCeti.alternatingFormInner_alternatingFormEquiv, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  exact norm_sq_koszul_le u 1 x

/-- **Contraction inequality, sharp form**: `|⟨ι_X β, ι_W γ⟩| ≤ |X| |W| |β| |γ|` for two-forms. -/
theorem abs_inner_curryLeft_le (X W : V) (β γ : V [⋀^Fin 2]→L[ℝ] ℝ) :
    |TauCeti.alternatingFormInner V 1 (β.curryLeft X) (γ.curryLeft W)| ≤
      ‖X‖ * ‖W‖ * Real.sqrt (TauCeti.alternatingFormInner V 2 β β) *
        Real.sqrt (TauCeti.alternatingFormInner V 2 γ γ) := by
  refine ((β.curryLeft X).abs_alternatingFormInner_le_sqrt_mul_sqrt (γ.curryLeft W)).trans ?_
  have h1 : Real.sqrt (TauCeti.alternatingFormInner V 1 (β.curryLeft X) (β.curryLeft X)) ≤
      ‖X‖ * Real.sqrt (TauCeti.alternatingFormInner V 2 β β) := by
    rw [← Real.sqrt_sq (norm_nonneg X), ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (alternatingFormInner_curryLeft_le X β)
  have h2 : Real.sqrt (TauCeti.alternatingFormInner V 1 (γ.curryLeft W) (γ.curryLeft W)) ≤
      ‖W‖ * Real.sqrt (TauCeti.alternatingFormInner V 2 γ γ) := by
    rw [← Real.sqrt_sq (norm_nonneg W), ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (alternatingFormInner_curryLeft_le W γ)
  calc _ ≤ (‖X‖ * Real.sqrt (TauCeti.alternatingFormInner V 2 β β)) *
        (‖W‖ * Real.sqrt (TauCeti.alternatingFormInner V 2 γ γ)) :=
        mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by ring

end Linear

variable {G : AtiyahHitchinGeometry}

/-- The interior product of a rough two-form at `y` is `curryLeft` of its value. -/
theorem interior_eq_curryLeft (X : (y : G.Y) → TangentSpace 𝓘₄ y)
    (β : TauCeti.RoughForm 𝓘₄ G.Y ℝ 2) (y : G.Y) :
    TauCeti.RoughForm.interior X β y = (β y).curryLeft (X y) := by
  ext v
  rfl

/-- **Lemma AL2, sharp form**: `|⟨ι_X β, ι_W γ⟩| ≤ |X| |W| |β| |γ|` at `y`. -/
theorem abs_inner_interior_le_sharp (X W : (y : G.Y) → TangentSpace 𝓘₄ y)
    (β γ : TauCeti.RoughForm 𝓘₄ G.Y ℝ 2) (y : G.Y) :
    |TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 1 (TauCeti.RoughForm.interior X β y)
        (TauCeti.RoughForm.interior W γ y)| ≤
      ‖X y‖ * ‖W y‖ * Real.sqrt (nsq β y) * Real.sqrt (nsq γ y) := by
  rw [interior_eq_curryLeft, interior_eq_curryLeft]
  exact abs_inner_curryLeft_le (V := TangentSpace 𝓘₄ y) (X y) (W y) (β y) (γ y)

/-- **Lemma AL2** (statement of `AlgebraLeaves.abs_inner_interior_le`):
`|⟨ι_X β, ι_W γ⟩| ≤ 2 |X| |W| |β| |γ|` at `y`. -/
theorem abs_inner_interior_le (X W : (y : G.Y) → TangentSpace 𝓘₄ y)
    (β γ : TauCeti.RoughForm 𝓘₄ G.Y ℝ 2) (y : G.Y) :
    |TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 1 (TauCeti.RoughForm.interior X β y)
        (TauCeti.RoughForm.interior W γ y)| ≤
      2 * ‖X y‖ * ‖W y‖ * Real.sqrt (nsq β y) * Real.sqrt (nsq γ y) := by
  refine (abs_inner_interior_le_sharp X W β γ y).trans ?_
  have h : 0 ≤ ‖X y‖ * ‖W y‖ * Real.sqrt (nsq β y) * Real.sqrt (nsq γ y) := by positivity
  linarith

end EinsteinSmallDiameter.AHL2.AlgebraLeavesAL2Aux1
