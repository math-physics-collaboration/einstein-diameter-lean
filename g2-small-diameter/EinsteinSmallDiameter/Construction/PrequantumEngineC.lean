import EinsteinSmallDiameter.Construction.PrequantumEngineB

/-!
# The engine with Lemma B as an existence statement

(This file holds only the rescaling step `generator_lifts_of_normalised`; the existence lemma is
`exists_datum_with_lifts'` of `PrequantumLift.lean` and `equivariant_prequantisation_ex` is in `PrequantumEngineCTop.lean`.)

A statement quantified over every bundle with connection would need parallel
transport, which no library provides. Only existence is ever used, so the engine is obtained from the single
lemma `exists_datum_with_lifts`: SOME bundle with connection of curvature `F'` (the concrete one of
`PrequantumEngineAForm`) carries normalised lifts of the generators. The formal rescaling argument of
`generator_lifts_exist'` is kept (`generator_lifts_of_normalised`).
-/

open scoped ContDiff Manifold Matrix

namespace EinsteinSmallDiameter.Construction.PrequantumCert

open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction

/-- The rescaling step of Lemma B: normalised lifts with relator values `rot_{s ∫_{D_j} F'/g_s}` and the relator-disc
periods in `2πg_s(ℤ + Er ℝ⁸)` give lifts satisfying all relators. -/
theorem generator_lifts_of_normalised {gs : ℝ} (hgs : 0 < gs) {F' : Form2} (D : TrivDatum gs F')
    (f : Fin 8 → TotDiff D) (hf : ∀ i, f i ∈ ThetaLifts D)
    (hproj : ∀ i p, D.proj (f i p) = actPi (piGenSub i) (D.proj p)) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hr : ∀ j, evalWord f (relWord j) = engineB_rotDiff D (s * plInt F' (discChain j) / gs))
    (hrel : ∃ (u : Fin 30 → ℤ) (t : Fin 8 → ℝ), ∀ j,
      plInt F' (discChain j) = 2 * Real.pi * gs * ((u j : ℝ) + (Er *ᵥ t) j)) :
    ∃ f : Fin 8 → TotDiff D, (∀ i, f i ∈ ThetaLifts D) ∧
      (∀ i p, D.proj (f i p) = actPi (piGenSub i) (D.proj p)) ∧ ∀ j, evalWord f (relWord j) = 1 := by
  obtain ⟨u, t, hu⟩ := hrel
  refine ⟨fun i => engineB_rotDiff D (-s * (2 * Real.pi * t i)) * f i,
    fun i => mul_mem (engineB_rotDiff_mem D _) (hf i), fun i p => ?_, fun j => ?_⟩
  · show D.proj (D.rot _ (f i p)) = _
    rw [D.proj_rot, hproj]
  · rw [engineB_evalWord_scale D f hf, hr j, ← engineB_rotDiff_add]
    have h1 : ((relWord j).map fun x => (x.2 : ℝ) * (-s * (2 * Real.pi * t x.1))).sum =
        -s * (2 * Real.pi) * (Er *ᵥ t) j := by
      rw [← engineB_wordsum t j, ← List.sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro x _
      ring
    rw [h1, hu j]
    rcases hs with rfl | rfl
    · have h2 : -(1 : ℝ) * (2 * Real.pi) * (Er *ᵥ t) j +
          1 * (2 * Real.pi * gs * ((u j : ℝ) + (Er *ᵥ t) j)) / gs = 2 * Real.pi * ((u j : ℤ) : ℝ) := by
        field_simp; ring
      rw [h2]
      ext p
      exact engineB_rot_two_pi_int D (u j) p
    · have h2 : -(-1 : ℝ) * (2 * Real.pi) * (Er *ᵥ t) j +
          (-1) * (2 * Real.pi * gs * ((u j : ℝ) + (Er *ᵥ t) j)) / gs = 2 * Real.pi * ((-u j : ℤ) : ℝ) := by
        push_cast; field_simp; ring
      rw [h2]
      ext p
      exact engineB_rot_two_pi_int D (-u j) p

end EinsteinSmallDiameter.Construction.PrequantumCert
