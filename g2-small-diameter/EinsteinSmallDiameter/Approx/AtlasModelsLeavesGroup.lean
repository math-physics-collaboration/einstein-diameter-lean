import EinsteinSmallDiameter.Approx.AtlasModelsLeavesGroupAux3

/-!
# The type (v) group as an explicit `TypeVGroup kbStd`

(A3)/(A6) of `ModelAmendments` need the CONCRETE group: the capped models
must realise every `A ∈ grp.Fg` as the linear part of an allowed map, so the lemmas have to know `Fg`. The existing lemma
`AtlasModelsSplit.typeVGroup_std : Nonempty (TypeVGroup kbStd)` forgets `Fg` and cannot be used for that. Here:
`signIso` (diagonal sign isometries), `signVecs` (the eight sign vectors with `εₐε_bε_c = 1` on the seven monomials of
`φ₀`), `signFg`, and `typeVGroupStd` whose Prop fields are the five lemmas below (finite algebra; plan as in the docstring
of `typeVGroup_std`). Hence `typeVGroup_std` is `⟨typeVGroupStd⟩`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence

-- `signIso`, `signVecs`, `signFg` are defined in `AtlasModelsLeavesGroupAux1.lean` (same namespace).

theorem GroupAux.signIso_mem_signFg {s : Fin 7 → Bool} (hs : s ∈ signVecs) : signIso s ∈ signFg := by
  classical
  simp only [signFg, List.mem_toFinset]
  exact List.mem_map_of_mem hs

/-- **G1 (finite algebra).** Every element of `signFg` fixes `φ₀`.
Plan: `pullAlt` of `elemForm ![a,b,c]` by `signIso s` is `εₐε_bε_c • elemForm ![a,b,c]` (evaluate on vectors: the
coordinates of `signIso s v` are `±vᵢ`, `PiLp`/`piLpCongrRight_apply`); check the seven products per element (`decide` on
`Bool`, 8 × 7 cases). -/
theorem signFg_fix_phi : ∀ A ∈ signFg, pullAlt (A.toContinuousLinearEquiv : E7 →L[ℝ] E7) stdPhi = stdPhi := by
  intro A hA
  obtain ⟨s, hs, rfl⟩ := GroupAux.mem_signFg hA
  exact GroupAux.fix_phi_diag s hs

/-- **G2.** No non-zero vector is fixed by all of `signFg`: for each coordinate `i` some sign vector has
`sᵢ = true` (`i = 0`: the fifth; `1`: the third; `2`: the second; `3`: the second; `4`: the second; `5`: the second;
`6`: the third), so `uᵢ = -uᵢ`. -/
theorem signFg_noFixed : ∀ u : E7, (∀ A ∈ signFg, A u = u) → u = 0 := by
  intro u hu
  apply GroupAux.noFixed_aux
  intro s hs i _
  exact congrArg (E7.coord i) (hu (signIso s) (GroupAux.signIso_mem_signFg hs))

/-- **G3.** Every element of `signFg` fixes the seven monomials `kbStd a` (same computation as G1). -/
theorem signFg_kb_inv : ∀ A ∈ signFg, ∀ a,
    pullAlt (A.toContinuousLinearEquiv : E7 →L[ℝ] E7) (kbStd a) = kbStd a := by
  intro A hA a
  obtain ⟨s, hs, rfl⟩ := GroupAux.mem_signFg hA
  exact GroupAux.kb_inv_diag s hs a

/-- **G4.** The seven monomials are orthonormal for `altInner3` (`(1/6)·Σ` over ordered triples: a
monomial `e^{abc}` evaluated on `(e_i, e_j, e_k)` is the sign of the permutation if `{i,j,k} = {a,b,c}` and `0` otherwise;
use the `sum7` technique of `G2/StandardCoeffIdentities.lean`, 49 pairs). -/
theorem kbStd_orth : ∀ a b, altInner3 (kbStd a) (kbStd b) = if a = b then 1 else 0 :=
  fun a b => GroupAux.kbStd_orth' a b

/-- **G5.** A 3-form fixed by all of `signFg` is a combination of the seven monomials: expand `c` in the
35 monomials `e^{abc}`, `a < b < c` (`c = Σ c(e_a,e_b,e_c) e^{abc}`); for each of the 28 other monomials one element of
`signFg` flips its sign (by inspection), so its coefficient vanishes. -/
theorem signFg_kb_span : ∀ c : Alt 3,
    (∀ A ∈ signFg, pullAlt (A.toContinuousLinearEquiv : E7 →L[ℝ] E7) c = c) →
      c ∈ Submodule.span ℝ (Set.range kbStd) := by
  intro c hc
  rw [GroupAux.kb_expand c (fun s hs => hc _ (GroupAux.signIso_mem_signFg hs))]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

/-- **The type (v) group with its explicit elements** (definition; fields = lemmas G1–G5). -/
noncomputable def typeVGroupStd : TypeVGroup kbStd where
  Fg := signFg
  fix_phi := signFg_fix_phi
  noFixed := signFg_noFixed
  kb_inv := signFg_kb_inv
  kb_orth := kbStd_orth
  kb_span := signFg_kb_span

/-- The elements of `typeVGroupStd` are the eight sign isometries (by definition). -/
theorem typeVGroupStd_Fg : typeVGroupStd.Fg = signFg := rfl

end Approx
end EinsteinSmallDiameter
