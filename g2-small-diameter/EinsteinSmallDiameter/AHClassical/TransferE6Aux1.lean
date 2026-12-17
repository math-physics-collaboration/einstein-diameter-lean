import EinsteinSmallDiameter.AHClassical.ToDataDefs
import TauCeti.Geometry.Manifold.Riemannian.HodgeStar

/-!
# Lemma E6: the Hodge star of two-forms in an orthonormal frame

Generic linear algebra: on an oriented four-dimensional inner product space, for an orthonormal
basis `b` with `vol(b) = s`, TauCeti's `formHodgeStar` satisfies `⋆β(b_c, b_d) = s β(b_a, b_b)`
for `(a, b, c, d)` an even permutation of `(0, 1, 2, 3)`. Proof from
`Orientation.formHodgeStar_apply_eq_sum` (sum over increasing pairs, no factor `1/2`): with an
orthonormal basis the dual basis is the basis itself, and only the pair complementary to the
evaluation pair contributes.
-/

open Module

namespace EinsteinSmallDiameter.AHClassical.TransferE6Aux1

open Set.powersetCard

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [_i : Fact (finrank ℝ V = 4)]

omit [FiniteDimensional ℝ V] _i in
/-- For an orthonormal basis, the dual basis for the inner product is the basis itself. -/
theorem dualBasis_eq_of_orthonormal {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ V)
    (hb : Orthonormal ℝ b) :
    LinearMap.BilinForm.dualBasis (innerₗ V) TauCeti.nondegenerate_inner b = b := by
  have hg : Matrix.gram ℝ b = 1 := by
    ext i j
    rw [Matrix.gram, Matrix.of_apply, orthonormal_iff_ite.mp hb i j, Matrix.one_apply]
  refine Basis.eq_of_apply_eq fun i ↦ ?_
  rw [b.dualBasis_innerₗ_eq_sum, hg, inv_one]
  simp [Matrix.one_apply]

/-- **The star on a complementary pair.** For an orthonormal basis `b`, an increasing pair `p` and
a pair `q` such that `p, q` together cover `Fin 4`, `⋆β(b ∘ q) = β(b ∘ p) · vol(b_p, b_q)`. -/
theorem star_pair (o : Orientation ℝ V (Fin 4)) (hkl : 2 + 2 = finrank ℝ V) (b : Basis (Fin 4) ℝ V)
    (hb : Orthonormal ℝ b) (β : V [⋀^Fin 2]→L[ℝ] ℝ) (p : Fin 2 ↪o Fin 4) (q : Fin 2 → Fin 4)
    (hcov : ∀ i, i ∉ Set.range p → i ∈ Set.range q) :
    o.formHodgeStar hkl β (b ∘ q) =
      β (b ∘ p) * o.volumeForm (Fin.append (b ∘ p) (b ∘ q) ∘ Fin.cast (hkl.trans _i.out).symm) := by
  classical
  rw [o.formHodgeStar_apply_eq_sum hkl b, dualBasis_eq_of_orthonormal b hb]
  rw [Finset.sum_eq_single (ofFinEmbEquiv p)]
  · rw [Equiv.symm_apply_apply]
  · intro s _ hs
    -- some element of `s` lies outside the range of `p`, hence in the range of `q`
    have hex : ∃ i ∈ (s : Finset (Fin 4)), i ∉ Set.range p := by
      by_contra hcon
      push Not at hcon
      apply hs
      have hsub : (s : Finset (Fin 4)) ⊆ ((ofFinEmbEquiv p : Set.powersetCard (Fin 4) 2) : Finset (Fin 4)) := by
        intro i hi
        have := hcon i hi
        exact (mem_ofFinEmbEquiv_iff_mem_range p i).2 this
      have hc : (((ofFinEmbEquiv p : Set.powersetCard (Fin 4) 2) : Finset (Fin 4))).card ≤
          (s : Finset (Fin 4)).card := by
        rw [card_eq, card_eq]
      exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub hc)
    obtain ⟨i, his, hip⟩ := hex
    obtain ⟨j, rfl⟩ := hcov i hip
    have hm : q j ∈ Set.range (ofFinEmbEquiv.symm s) :=
      (mem_range_ofFinEmbEquiv_symm_iff_mem s (q j)).2 his
    obtain ⟨m, hm⟩ := hm
    apply mul_eq_zero_of_right
    apply AlternatingMap.map_eq_zero_of_eq _ _ (i := Fin.cast (hkl.trans _i.out) (Fin.castAdd 2 m))
      (j := Fin.cast (hkl.trans _i.out) (Fin.natAdd 2 j))
    · simp only [Function.comp_apply, Fin.cast_eq_self, Fin.append_left, Fin.append_right, hm]
    · intro h
      have := congrArg Fin.val h
      simp at this
      omega
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `Fin.append` commutes with post-composition by a basis. -/
theorem append_comp (b : Fin 4 → V) (p q : Fin 2 → Fin 4) (k : Fin (2 + 2)) :
    Fin.append (b ∘ p) (b ∘ q) k = b (Fin.append p q k) := by
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
  · simp only [Fin.append_left, Function.comp_apply]
  · simp only [Fin.append_right, Function.comp_apply]

/-- **The star on a complementary pair, with the permutation made explicit.** -/
theorem star_case (o : Orientation ℝ V (Fin 4)) (hkl : 2 + 2 = finrank ℝ V) (b : Basis (Fin 4) ℝ V)
    (hb : Orthonormal ℝ b) (β : V [⋀^Fin 2]→L[ℝ] ℝ) (p : Fin 2 ↪o Fin 4) (q : Fin 2 → Fin 4)
    (σ : Equiv.Perm (Fin 4)) (hcov : ∀ i, (p 0 = i ∨ p 1 = i) ∨ (q 0 = i ∨ q 1 = i))
    (hσ : ∀ i : Fin 4, σ i = Fin.append p q (Fin.cast (show 4 = 2 + 2 from rfl) i)) :
    o.formHodgeStar hkl β (b ∘ q) =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * (β (b ∘ p) * o.volumeForm b) := by
  have hcov' : ∀ i, i ∉ Set.range p → i ∈ Set.range q := by
    intro i hi
    rcases hcov i with (h | h) | (h | h)
    · exact absurd ⟨0, h⟩ hi
    · exact absurd ⟨1, h⟩ hi
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  rw [star_pair o hkl b hb β p q hcov']
  have ht : Fin.append (b ∘ p) (b ∘ q) ∘ Fin.cast (hkl.trans _i.out).symm = b ∘ σ := by
    funext i
    rw [Function.comp_apply, append_comp, Function.comp_apply, hσ]
  rw [ht, o.volumeForm.map_perm b σ, Units.smul_def, zsmul_eq_mul]
  ring

/-- The increasing pair `(0, 1)`. -/
def emb01 : Fin 2 ↪o Fin 4 := OrderEmbedding.ofStrictMono ![0, 1] (by decide)

/-- The increasing pair `(0, 2)`. -/
def emb02 : Fin 2 ↪o Fin 4 := OrderEmbedding.ofStrictMono ![0, 2] (by decide)

/-- The increasing pair `(0, 3)`. -/
def emb03 : Fin 2 ↪o Fin 4 := OrderEmbedding.ofStrictMono ![0, 3] (by decide)

/-- The increasing pair `(1, 2)`. -/
def emb12 : Fin 2 ↪o Fin 4 := OrderEmbedding.ofStrictMono ![1, 2] (by decide)

/-- The increasing pair `(1, 3)`. -/
def emb13 : Fin 2 ↪o Fin 4 := OrderEmbedding.ofStrictMono ![1, 3] (by decide)

/-- The increasing pair `(2, 3)`. -/
def emb23 : Fin 2 ↪o Fin 4 := OrderEmbedding.ofStrictMono ![2, 3] (by decide)

/-- **E6, linear-algebra form.** For an orthonormal frame `F` of an oriented four-dimensional inner
product space with `vol(F) = s`, `⋆β(F_c, F_d) = s β(F_a, F_b)` for `(a, b, c, d)` even. -/
theorem star_frame_vec (o : Orientation ℝ V (Fin 4)) (hkl : 2 + 2 = finrank ℝ V) (F : Fin 4 → V)
    (hF : Orthonormal ℝ F) (s : ℝ) (hs : o.volumeForm F = s) (β : V [⋀^Fin 2]→L[ℝ] ℝ) :
    o.formHodgeStar hkl β ![F 0, F 1] = s * β ![F 2, F 3] ∧
    o.formHodgeStar hkl β ![F 0, F 2] = s * β ![F 3, F 1] ∧
    o.formHodgeStar hkl β ![F 0, F 3] = s * β ![F 1, F 2] ∧
    o.formHodgeStar hkl β ![F 2, F 3] = s * β ![F 0, F 1] ∧
    o.formHodgeStar hkl β ![F 3, F 1] = s * β ![F 0, F 2] ∧
    o.formHodgeStar hkl β ![F 1, F 2] = s * β ![F 0, F 3] := by
  have hcard : Fintype.card (Fin 4) = finrank ℝ V := by rw [Fintype.card_fin, _i.out]
  set b : Basis (Fin 4) ℝ V := basisOfOrthonormalOfCardEqFinrank hF hcard with hbdef
  have hbF : (b : Fin 4 → V) = F := coe_basisOfOrthonormalOfCardEqFinrank hF hcard
  have hb : Orthonormal ℝ b := by rw [hbF]; exact hF
  have hvb : o.volumeForm b = s := by rw [hbF]; exact hs
  have hv : ∀ c d : Fin 4, ![F c, F d] = (b : Fin 4 → V) ∘ ![c, d] := by
    intro c d; rw [hbF]; funext i; fin_cases i <;> rfl
  have hanti : β ![F 3, F 1] = -β ![F 1, F 3] := by
    have := β.toAlternatingMap.map_swap ![F 1, F 3] (i := 0) (j := 1) (by decide)
    have h2 : ![F 3, F 1] = ![F 1, F 3] ∘ Equiv.swap (0 : Fin 2) 1 := by
      funext i; fin_cases i <;> rfl
    rw [h2]; exact this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hv, hv, star_case o hkl b hb β (emb23) ![0, 1]
      (Equiv.swap 0 2 * Equiv.swap 1 3) (by decide) (by decide), hvb]
    simp only [emb23, OrderEmbedding.coe_ofStrictMono]
    rw [show Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3) = 1 by decide]
    simp; ring
  · rw [hv, hanti, hv, star_case o hkl b hb β (emb13) ![0, 2]
      (Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 2 3) (by decide) (by decide), hvb]
    simp only [emb13, OrderEmbedding.coe_ofStrictMono]
    rw [show Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 3 * Equiv.swap 2 3) = -1 by
      decide]
    simp; ring
  · rw [hv, hv, star_case o hkl b hb β (emb12) ![0, 3]
      (Equiv.swap 0 1 * Equiv.swap 1 2) (by decide) (by decide), hvb]
    simp only [emb12, OrderEmbedding.coe_ofStrictMono]
    rw [show Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2) = 1 by decide]
    simp; ring
  · rw [hv, hv, star_case o hkl b hb β (emb01) ![2, 3]
      1 (by decide) (by decide), hvb]
    simp only [emb01, OrderEmbedding.coe_ofStrictMono]
    simp; ring
  · rw [hv, hv, star_case o hkl b hb β (emb02) ![3, 1]
      (Equiv.swap 1 2 * Equiv.swap 2 3) (by decide) (by decide), hvb]
    simp only [emb02, OrderEmbedding.coe_ofStrictMono]
    rw [show Equiv.Perm.sign (Equiv.swap (1 : Fin 4) 2 * Equiv.swap 2 3) = 1 by decide]
    simp; ring
  · rw [hv, hv, star_case o hkl b hb β (emb03) ![1, 2]
      (Equiv.swap 1 3 * Equiv.swap 2 3) (by decide) (by decide), hvb]
    simp only [emb03, OrderEmbedding.coe_ofStrictMono]
    rw [show Equiv.Perm.sign (Equiv.swap (1 : Fin 4) 3 * Equiv.swap 2 3) = 1 by decide]
    simp; ring

section Manifold

open scoped Manifold ContDiff
open Bundle

local notation "𝓘₄" => 𝓘(ℝ, EinsteinSmallDiameter.Construction.E4)

/-- **Lemma E6** (`TransferLeaves.hodgeStar_frame`). -/
theorem hodgeStar_frame' (Q : AtiyahHitchinClassical)
    (o : TauCeti.Manifold.Orientation 𝓘₄ Q.Y (Fin 4)) (y : Q.Y)
    (F : Fin 4 → TangentSpace 𝓘₄ y) (hF : Orthonormal ℝ F) (s : ℝ)
    (hs : TauCeti.riemannianVolumeForm o y F = s) (β : TauCeti.RoughForm 𝓘₄ Q.Y ℝ 2) :
    (TauCeti.RoughForm.hodgeStar (k := 2) (l := 2) o rfl β) y ![F 0, F 1] = s * β y ![F 2, F 3] ∧
    (TauCeti.RoughForm.hodgeStar (k := 2) (l := 2) o rfl β) y ![F 0, F 2] = s * β y ![F 3, F 1] ∧
    (TauCeti.RoughForm.hodgeStar (k := 2) (l := 2) o rfl β) y ![F 0, F 3] = s * β y ![F 1, F 2] ∧
    (TauCeti.RoughForm.hodgeStar (k := 2) (l := 2) o rfl β) y ![F 2, F 3] = s * β y ![F 0, F 1] ∧
    (TauCeti.RoughForm.hodgeStar (k := 2) (l := 2) o rfl β) y ![F 3, F 1] = s * β y ![F 0, F 2] ∧
    (TauCeti.RoughForm.hodgeStar (k := 2) (l := 2) o rfl β) y ![F 1, F 2] = s * β y ![F 0, F 3] := by
  let := o.fact_finrank_tangentSpace y
  rw [TauCeti.riemannianVolumeForm_apply] at hs
  simp only [TauCeti.RoughForm.hodgeStar_apply]
  exact star_frame_vec (o.orientationAt y) _ F hF s hs (β y)

end Manifold

end EinsteinSmallDiameter.AHClassical.TransferE6Aux1
