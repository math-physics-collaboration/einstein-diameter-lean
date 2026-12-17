import EinsteinSmallDiameter.Existence.SolvInstStepsSplit3Aux7
import EinsteinSmallDiameter.Existence.SolvInstStepsSplit3Aux4

/-!
# Helpers (8): `j` has dense range (`step3_j_dense`)

For smooth `χ`: `χ = σ + 𝔤W` with `σ ∈ 𝒮²`, `W ∈ H¹` (`exists_gdecomp`); the weak equation
`𝔤*𝔤W = 𝔤*χ` (`gauge_adj_H1`) and `gg_reg` give `W ∈ H²`; then `f = ⋆(χ - 𝔤W) ∈ H¹(Λ⁴)` gives
`y = (f, d f) ∈ 𝒴` with `B(y) = 0` (`grpD_key_B`), `y ∈ ker β` (`hinj`) and `j y = σ = Πχ`.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set MeasureTheory

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace GrpE

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

variable {D : G2Datum} (O : SolvOps D)

set_option maxRecDepth 200000 in
/-- **Proved (uses `exists_gdecomp`, `gg_reg`, `grpD_key_B`).** For smooth `χ`, `Π χ ∈ range j`. -/
theorem j_core (β : YH O →L[ℝ] VH O) (hβ : BetaChar O β)
    (hinj : ∀ v : VH O, (O.dirac 1 (VH.val O v)).1 = 0 → v = 0)
    (j : LinearMap.ker (β : YH O →ₗ[ℝ] VH O) →L[ℝ] Sig D)
    (hj : ∀ y, (j y : L2F D 3) = starL2F D (toL2 D 4 (YH.val O (y : YH O)).fst))
    (χ : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (hχ : TauCeti.IsSmoothForm 𝓘₇ ∞ χ) :
    ∃ y, j y = (Sig D).orthogonalProjectionOnto (smL D 3 χ) := by
  set ζ : L2F D 3 := smL D 3 χ with hζ
  obtain ⟨W, hW⟩ := exists_gdecomp O ζ
  have hweak : ∀ Z : (x : D.M) → TangentSpace 𝓘₇ x, SmoothVF D.toSevenManifold Z →
      ⟪toL2 D 3 (O.gmap W), smL D 3 (D.gaugeMap Z)⟫ =
        ⟪toL2 D 1 (O.gauge (smH D.toSevenManifold 3 1 χ)), smL D 1 (flatφ D.φ Z)⟫ := by
    intro Z hZ
    have h1 : ⟪ζ - toL2 D 3 (O.gmap W), smL D 3 (D.gaugeMap Z)⟫ = 0 := hW Z hZ
    rw [inner_sub_left, sub_eq_zero] at h1
    rw [← h1, ← gauge_adj_H1 O _ Z hZ, smH_incl (by norm_num) χ hχ]
  obtain ⟨h12, W₂, hW₂⟩ := gg_reg O W _ hweak
  set u : HF D.toSevenManifold 3 1 := smH D.toSevenManifold 3 1 χ - O.gmap2 W₂ with hu
  have hincl_u : (formSCP D.toSevenManifold 3).inclusion (by norm_num : (0 : ℝ) ≤ 1) u =
      smH D.toSevenManifold 3 0 χ - O.gmap W := by
    rw [hu, map_sub, smH_incl (by norm_num) χ hχ, incl_gmap2, hW₂]
  have hσ : toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) u) = ζ - toL2 D 3 (O.gmap W) := by
    rw [hincl_u, map_sub]
  have hmem : toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) u) ∈ Sig D := by
    rw [hσ]; exact hW
  -- the element y of 𝒴
  let f : HF D.toSevenManifold 4 1 := O.star31 u
  have hdf := (exists_d41 O).choose_spec f
  obtain ⟨Y, hY⟩ := exists_mkY_aux O (Z := ℝ)
    (((1 : ℝ →L[ℝ] ℝ)).smulRight ((formSCP D.toSevenManifold 4).inclusion (by norm_num) f))
    (((1 : ℝ →L[ℝ] ℝ)).smulRight (d41 O f))
    (fun t => by
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, map_smul]
      rw [hdf]; rfl)
  have hy1 : (YH.val O (Y 1)).fst = (formSCP D.toSevenManifold 4).inclusion (by norm_num) f := by
    have := (hY 1).1
    simpa using this
  have hy2 : (YH.val O (Y 1)).snd = d41 O f := by
    have := (hY 1).2
    simpa using this
  have hstar : starL2F D (toL2 D 4 ((formSCP D.toSevenManifold 4).inclusion (by norm_num) f)) =
      toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) u) := star_star_H1 O u
  -- B(y) = 0
  have hB : O.B ((YH.val O (Y 1)).fst, (YH.val O (Y 1)).snd) = 0 := by
    rw [hy1, hy2]
    have h0 : toL2 D 1 (O.B ((formSCP D.toSevenManifold 4).inclusion (by norm_num) f, d41 O f)) = 0 := by
      refine grpD_eq_zero_of_flat _ (fun Z hZ => ?_)
      rw [grpD_key_B O (starL2F D) (exists_starL2F D).choose_spec.1 (d41 O)
        (exists_d41 O).choose_spec f Z hZ, hstar]
      have := hmem Z hZ
      rw [this, mul_zero]
    exact (toL2 D 1).injective (h0.trans (map_zero _).symm)
  have hker : β (Y 1) = 0 := hinj _ (by rw [hβ (Y 1), hB])
  refine ⟨⟨Y 1, LinearMap.mem_ker.2 hker⟩, ?_⟩
  -- identify `j y` with `Π ζ`
  have hjy : (j ⟨Y 1, LinearMap.mem_ker.2 hker⟩ : L2F D 3) =
      toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) u) := by
    rw [hj]
    show starL2F D (toL2 D 4 (YH.val O (Y 1)).fst) = _
    rw [hy1, hstar]
  set ρ : L2F D 3 := toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion (by norm_num)
    (O.gmap2 W₂)) with hρ
  have hρo : ρ ∈ (Sig D)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    exact orth_gmap2 O W₂ v hv
  have hsplit : ζ = toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) u) + ρ := by
    rw [hu, map_sub, map_sub, hρ]
    show ζ = _
    rw [smH_incl (by norm_num) χ hχ]
    simp [hζ, smL]
  apply Subtype.ext
  rw [hjy]
  conv_rhs => rw [hsplit]
  rw [map_add]
  have h1 := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := Sig D) ⟨_, hmem⟩
  rw [h1, (Submodule.orthogonalProjectionOnto_eq_zero_iff).2 hρo, add_zero]

/-- **Proved (from `j_core`).** `j` has dense range. -/
theorem j_dense_aux (β : YH O →L[ℝ] VH O) (hβ : BetaChar O β)
    (hinj : ∀ v : VH O, (O.dirac 1 (VH.val O v)).1 = 0 → v = 0)
    (j : LinearMap.ker (β : YH O →ₗ[ℝ] VH O) →L[ℝ] Sig D)
    (hj : ∀ y, (j y : L2F D 3) = starL2F D (toL2 D 4 (YH.val O (y : YH O)).fst)) :
    DenseRange j := by
  intro z
  have hz : (z : L2F D 3) ∈ closure {x | ∃ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 3,
      TauCeti.IsSmoothForm 𝓘₇ ∞ w ∧ smL D 3 w = x} := by
    have := map_mem_closure (toL2 D 3).continuous
      (smH_dense D.toSevenManifold 3 0 ((toL2 D 3).symm (z : L2F D 3)))
      (t := {x | ∃ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 3,
        TauCeti.IsSmoothForm 𝓘₇ ∞ w ∧ smL D 3 w = x}) (fun x hx => by
        obtain ⟨w, hw, he⟩ := hx
        exact ⟨w, hw, by rw [← he]⟩)
    simpa using this
  have h2 := map_mem_closure (Sig D).orthogonalProjectionOnto.continuous hz
    (t := Set.range j) (fun x hx => by
      obtain ⟨w, hw, he⟩ := hx
      obtain ⟨y, hy⟩ := j_core O β hβ hinj j hj w hw
      exact ⟨y, by rw [hy, ← he]⟩)
  rwa [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at h2

end GrpE
end Existence
end EinsteinSmallDiameter
