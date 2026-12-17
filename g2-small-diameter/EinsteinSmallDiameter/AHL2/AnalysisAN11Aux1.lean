import EinsteinSmallDiameter.AHL2.CutoffLeaves

/-!
# Lemma AN11: a form with vanishing Lie derivative along `ξ_j` is invariant under the rotations `φ_s`

Proof of `AnalysisLeaves.flow_invariant` . Lemma AN1 (`hasDerivAt_pullback_flow`, same lemma file) enters as the hypothesis
`hpb`; lemma GR1 (`GroupLeaves.rotSO3_add`) is used directly. Route: the derivative at a time `u` of
`s ↦ (φ_s^* α)_x` is `(φ_u^* L_{ξ_j} α)_x` (`φ_{u'} = φ_{u' − u} ∘ φ_u`, `TauCeti.hasDerivAt_mpullback_of_eq_comp`
and AN1 shifted by `u`), then `TauCeti.mpullback_eq_of_forall_mlieDerivForm_eq_zero` and `φ_0 = id`.
-/

open scoped ContDiff Manifold Topology
open Bundle

namespace EinsteinSmallDiameter.AHL2.AnalysisAN11Aux1

open EinsteinSmallDiameter.AHL2 EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction

local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (G : AtiyahHitchinGeometry)

/-- The group law of the rotations about one axis: `φ_{u'} = φ_{u' − u} ∘ φ_u` (GR1 and `rot_mul`). -/
theorem flow_eq_comp (j : Fin 3) (u u' : ℝ) : flow G j u' = flow G j (u' - u) ∘ flow G j u := by
  funext x
  simp only [flow, Function.comp_apply, ← G.rot_mul, ← GroupLeaves.rotSO3_add, sub_add_cancel]

/-- `φ_0` is the identity. -/
theorem flow_zero (j : Fin 3) : flow G j 0 = id := by
  funext x
  simp only [flow, AHXiAux2.rotSO3_zero, G.rot_one, id]

/-- Each rotation `φ_u` is differentiable. -/
theorem mdifferentiableAt_flow (j : Fin 3) (u : ℝ) (x : G.Y) :
    MDifferentiableAt 𝓘₄ 𝓘₄ (flow G j u) x :=
  ((G.rot_smooth (rotSO3 j u)) x).mdifferentiableAt (by simp)

/-- **The velocity of the pull-backs at any time** (from AN1): `d/ds|_{s=u} (φ_s^* α)_x = (φ_u^* L_{ξ_j} α)_x`. -/
theorem hasDerivAt_pullback_flow_at
    (hpb : ∀ (j : Fin 3) {k : ℕ} (α : TauCeti.SmoothForm 𝓘₄ G.Y ℝ k) (y : G.Y),
      HasDerivAt (F := E4 [⋀^Fin k]→L[ℝ] ℝ) (fun s ↦ TauCeti.mpullback 𝓘₄ 𝓘₄ (flow G j s) α.val y)
        (TauCeti.mlieDerivForm (gen G j) α.val y) 0)
    (j : Fin 3) {k : ℕ} (α : TauCeti.SmoothForm 𝓘₄ G.Y ℝ k) (u : ℝ) (x : G.Y) :
    HasDerivAt (F := E4 [⋀^Fin k]→L[ℝ] ℝ) (fun s ↦ TauCeti.mpullback 𝓘₄ 𝓘₄ (flow G j s) α.val x)
      (TauCeti.mpullback 𝓘₄ 𝓘₄ (flow G j u) (TauCeti.mlieDerivForm (gen G j) α.val) x) u := by
  have h0 := hpb j α (flow G j u x)
  have h0' : HasDerivAt (F := E4 [⋀^Fin k]→L[ℝ] ℝ)
      (fun s ↦ TauCeti.mpullback 𝓘₄ 𝓘₄ (flow G j s) α.val (flow G j u x))
      (TauCeti.mlieDerivForm (gen G j) α.val (flow G j u x)) (u - u) := by
    simpa only [sub_self] using h0
  have h1 := h0'.comp_sub_const u u
  exact TauCeti.hasDerivAt_mpullback_of_eq_comp (ψ := flow G j)
    (χ := fun s ↦ flow G j (s - u)) (g := flow G j u)
    (Filter.Eventually.of_forall fun u' ↦ Filter.EventuallyEq.of_eq (flow_eq_comp G j u u'))
    (mdifferentiableAt_flow G j u x)
    (Filter.Eventually.of_forall fun u' ↦ mdifferentiableAt_flow G j (u' - u) _) h1

/-- **Lemma AN11.** If `L_{ξ_j} β = 0` then `φ_s^* β = β` for all `s`. -/
theorem flow_invariant'
    (hpb : ∀ (j : Fin 3) {k : ℕ} (α : TauCeti.SmoothForm 𝓘₄ G.Y ℝ k) (y : G.Y),
      HasDerivAt (F := E4 [⋀^Fin k]→L[ℝ] ℝ) (fun s ↦ TauCeti.mpullback 𝓘₄ 𝓘₄ (flow G j s) α.val y)
        (TauCeti.mlieDerivForm (gen G j) α.val y) 0)
    (j : Fin 3) (β : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2)
    (h : TauCeti.mlieDerivForm (gen G j) β.val = 0) (s : ℝ) :
    TauCeti.mpullback 𝓘₄ 𝓘₄ (flow G j s) β.val = β.val := by
  have hc := TauCeti.mpullback_eq_of_forall_mlieDerivForm_eq_zero (ψ := flow G j)
    (V := fun _ ↦ gen G j) (α := β.val)
    (fun u x ↦ hasDerivAt_pullback_flow_at G hpb j β u x) (fun _ ↦ h) s 0
  rw [hc, flow_zero, TauCeti.mpullback_id]

end EinsteinSmallDiameter.AHL2.AnalysisAN11Aux1
