import EinsteinSmallDiameter.Approx.AtlasModelsDefsFieldsAux1

/-! Helper lemmas for the lemmas F4, F5, F6, F7 of `AtlasModelsDefsFields.lean`. -/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

namespace FieldsAux

theorem bIdx_inj : Function.Injective bIdx := by decide

theorem sgnV_mem (k : Fin 8) : sgnV k ∈ signVecs := by
  fin_cases k <;> simp [sgnV, signVecs]

theorem signIso_sgnV_mem (k : Fin 8) : signIso (sgnV k) ∈ signFg :=
  GroupAux.signIso_mem_signFg (sgnV_mem k)

theorem exists_k_of_mem {s : Fin 7 → Bool} (hs : s ∈ signVecs) : ∃ k : Fin 8, sgnV k = s := by
  simp only [signVecs, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩, ⟨7, rfl⟩]

theorem signIso_zero : signIso (sgnV 0) = LinearIsometryEquiv.refl ℝ E7 := by
  ext v : 1
  refine E7.ext fun i => ?_
  rw [GroupAux.coord_signIso]
  have : sgnV 0 i = false := by fin_cases i <;> rfl
  simp [GroupAux.sgn, this]

theorem exists_vec (r : Fin 4 → ℝ) : ∃ b : E7, ∀ t, E7.coord (bIdx t) b = r t := by
  classical
  refine ⟨E7.ofFun (fun c => if h : ∃ t, bIdx t = c then r h.choose else 0), fun t => ?_⟩
  have h : ∃ t', bIdx t' = bIdx t := ⟨t, rfl⟩
  rw [E7.coord_ofFun, dif_pos h, bIdx_inj h.choose_spec]

theorem mk_induced (P : Params) (y : H) (s : ℝ) (k : Fin 8) (γ : Fin 4 → ℤ) (h0 : Even (γ 0 - γ 2))
    (h1 : Even (γ 1 - γ 3)) (b : E7)
    (hb : ∀ i : Fin 4, E7.coord (bIdx i) b =
      (sgnR k (bIdx i) * (coordL P (bIdx i) * hY y (bIdx i)) - coordL P (bIdx i) * hY y (bIdx i) +
        coordL P (bIdx i) * (2 * γ i + sK k i)) / s) :
    ∃ g ∈ inducedMaps P y s, g.A = signIso (sgnV k) ∧ g.b = b :=
  ⟨⟨signIso (sgnV k), b, signFg_fix_phi _ (signIso_sgnV_mem k)⟩, ⟨k, γ, h0, h1, rfl, hb⟩, rfl, rfl⟩

theorem inducedMaps_transl' (P : Params) (y : H) (s : ℝ) :
    ∀ u ∈ fibreV, ∃ g ∈ inducedMaps P y s, g.A = LinearIsometryEquiv.refl ℝ E7 ∧ g.b = u := by
  intro u hu
  obtain ⟨g, hg, hA, hb⟩ := mk_induced P y s 0 (fun _ => 0) (by simp) (by simp) u (fun t => by
    rw [fibreV_coord hu (bIdx t) (by fin_cases t <;> simp [bIdx])]
    have h1 : sgnR 0 (bIdx t) = 1 := by
      have : sgnV 0 (bIdx t) = false := by fin_cases t <;> rfl
      simp [sgnR, this]
    have h2 : (sK 0 t : ℝ) = 0 := by fin_cases t <;> simp [sK]
    simp [h1, h2])
  exact ⟨g, hg, hA.trans signIso_zero, hb⟩

theorem inducedMaps_noFixed' (P : Params) (y : H) (s : ℝ) :
    ∀ u : E7, (∀ g ∈ inducedMaps P y s, g.A u = u) → u = 0 := by
  intro u hu
  apply signFg_noFixed
  intro A hA
  obtain ⟨s0, hs0, rfl⟩ := GroupAux.mem_signFg hA
  obtain ⟨k, rfl⟩ := exists_k_of_mem hs0
  obtain ⟨b, hb⟩ := exists_vec fun i => (sgnR k (bIdx i) * (coordL P (bIdx i) * hY y (bIdx i)) -
    coordL P (bIdx i) * hY y (bIdx i) + coordL P (bIdx i) * (2 * ((fun _ => (0:ℤ)) i) + sK k i)) / s
  obtain ⟨g, hg, hA, -⟩ := mk_induced P y s k (fun _ => 0) (by simp) (by simp) b hb
  have := hu g hg
  rwa [hA] at this

/-- Translation by `u` in the direction of all planes of a family preserves its union. -/
theorem transl_image_iUnion (S : Set (AffineSubspace ℝ E7)) (u : E7) (hu : ∀ Q ∈ S, u ∈ Q.direction) :
    (fun p : E7 => p + u) '' (⋃ Q ∈ S, (Q : Set E7)) = ⋃ Q ∈ S, (Q : Set E7) := by
  ext x
  simp only [Set.mem_image, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨p, ⟨Q, hQ, hp⟩, rfl⟩
    refine ⟨Q, hQ, ?_⟩
    have := (AffineSubspace.vadd_mem_iff_mem_direction u hp).2 (hu Q hQ)
    simpa [add_comm] using this
  · rintro ⟨Q, hQ, hx⟩
    refine ⟨x - u, ⟨Q, hQ, ?_⟩, by simp⟩
    have := (AffineSubspace.vadd_mem_iff_mem_direction (-u) hx).2 ((Q.direction).neg_mem (hu Q hQ))
    simpa [sub_eq_add_neg, add_comm] using this

theorem clusterMaps_transl' (P : Params) (y : H) (s W : ℝ)
    (hdir : ∀ Q ∈ mdlLcl P y s W, fibreV ≤ Q.direction) :
    ∀ u ∈ fibreV, ∃ g ∈ clusterMaps P y s W, g.A = LinearIsometryEquiv.refl ℝ E7 ∧ g.b = u := by
  intro u hu
  obtain ⟨g, hg, hA, hb⟩ := inducedMaps_transl' P y s u hu
  refine ⟨g, ⟨hg, ?_⟩, hA, hb⟩
  have : g.toFun = fun p : E7 => p + u := by
    funext p; simp [AllowedMap.toFun, hA, hb]
  rw [this]
  exact transl_image_iUnion _ u fun Q hQ => hdir Q hQ hu

end FieldsAux
end Approx
end EinsteinSmallDiameter
