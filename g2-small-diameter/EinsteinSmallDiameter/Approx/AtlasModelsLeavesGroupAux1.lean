import EinsteinSmallDiameter.Approx.AtlasModelsSplit

/-! Auxiliary lemmas for the group lemmas G1–G5 (`AtlasModelsLeavesGroup.lean`): sign isometries in coordinates. -/

open scoped ContDiff Manifold NNReal ENNReal Topology

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence


/-- The diagonal sign isometry `diag(ε₀, …, ε₆)` of `ℝ⁷`, `εᵢ = -1` iff `s i`. -/
noncomputable def signIso (s : Fin 7 → Bool) : E7 ≃ₗᵢ[ℝ] E7 :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun i : Fin 7 => if s i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

/-- The eight sign vectors (`true` = `-1`) with `εₐε_bε_c = 1` on the monomials `016, 024, 035, 123, 145, 346, 256` of
`φ₀` (computed by enumeration of `{±1}⁷`; the identity is the first). -/
def signVecs : List (Fin 7 → Bool) :=
  [![false, false, false, false, false, false, false],
   ![false, false, true, true, true, true, false],
   ![false, true, false, true, false, true, true],
   ![false, true, true, false, true, false, true],
   ![true, false, false, false, true, true, true],
   ![true, false, true, true, false, false, true],
   ![true, true, false, true, true, false, false],
   ![true, true, true, false, false, true, false]]

open Classical in
/-- The type (v) group `Fg`: the eight diagonal sign isometries of `signVecs`. -/
noncomputable def signFg : Finset (E7 ≃ₗᵢ[ℝ] E7) := (signVecs.map signIso).toFinset

namespace GroupAux

/-- A linear map of `E7` acting diagonally with the factors `c i`. -/
theorem pull_elemForm {k : ℕ} (T : E7 →L[ℝ] E7) (c : Fin 7 → ℝ)
    (hT : ∀ v i, E7.coord i (T v) = c i * E7.coord i v) (idx : Fin k → Fin 7) :
    pullAlt T (elemForm idx) = (∏ r, c (idx r)) • elemForm idx := by
  ext v
  simp only [pullAlt, elemForm, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    AlternatingMap.coe_toContinuousAlternatingMap, ContinuousAlternatingMap.smul_apply,
    AlternatingMap.compLinearMap_apply, Matrix.detRowAlternating_apply, smul_eq_mul]
  have : (Matrix.of fun r j => (coordTuple idx (T (v r))) j) =
      (Matrix.of fun r j => c (idx j) * (coordTuple idx (v r)) j) := by
    ext r j
    simp [coordTuple, hT]
  have h2 : (Matrix.of fun i => (coordTuple idx) ((⇑T ∘ v) i)) =
      (Matrix.of fun r j => c (idx j) * (coordTuple idx) (v r) j) := this
  rw [h2]
  exact Matrix.det_mul_row (fun j => c (idx j)) (Matrix.of fun i => (coordTuple idx) (v i))

/-- The real sign `εᵢ`. -/
def sgn (s : Fin 7 → Bool) (i : Fin 7) : ℝ := if s i then -1 else 1

theorem coord_signIso (s : Fin 7 → Bool) (v : E7) (i : Fin 7) :
    E7.coord i (signIso s v) = sgn s i * E7.coord i v := by
  have : E7.coord i (signIso s v) = (if s i then LinearIsometryEquiv.neg ℝ else
      LinearIsometryEquiv.refl ℝ ℝ) (E7.coord i v) := rfl
  rw [this, sgn]
  split_ifs <;> simp

theorem pullAlt_add {k : ℕ} (T : E7 →L[ℝ] E7) (w η : Alt k) :
    pullAlt T (w + η) = pullAlt T w + pullAlt T η := by ext v; simp [pullAlt]

theorem pullAlt_neg {k : ℕ} (T : E7 →L[ℝ] E7) (w : Alt k) :
    pullAlt T (-w) = -pullAlt T w := by ext v; simp [pullAlt]

theorem pullAlt_sub {k : ℕ} (T : E7 →L[ℝ] E7) (w η : Alt k) :
    pullAlt T (w - η) = pullAlt T w - pullAlt T η := by ext v; simp [pullAlt]

theorem stdPhi_eq : stdPhi = -kbStd 0 - kbStd 1 + kbStd 2 + kbStd 3 + kbStd 4 + kbStd 5 + kbStd 6 := rfl

theorem mem_signFg {A : E7 ≃ₗᵢ[ℝ] E7} (h : A ∈ signFg) : ∃ s ∈ signVecs, A = signIso s := by
  classical
  simp only [signFg, List.mem_toFinset, List.mem_map] at h
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨s, hs, rfl⟩

/-- the seven sign conditions for the elements of `signVecs`. -/
theorem signVecs_prod (s : Fin 7 → Bool) (hs : s ∈ signVecs) :
    sgn s 0 * (sgn s 1 * sgn s 6) = 1 ∧ sgn s 0 * (sgn s 2 * sgn s 4) = 1 ∧ sgn s 0 * (sgn s 3 * sgn s 5) = 1 ∧
    sgn s 1 * (sgn s 2 * sgn s 3) = 1 ∧ sgn s 1 * (sgn s 4 * sgn s 5) = 1 ∧ sgn s 3 * (sgn s 4 * sgn s 6) = 1 ∧
    sgn s 2 * (sgn s 5 * sgn s 6) = 1 := by
  simp only [signVecs, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [sgn]

theorem kb_inv_diag (s : Fin 7 → Bool) (hs : s ∈ signVecs) (a : Fin 7) :
    pullAlt ((signIso s).toContinuousLinearEquiv : E7 →L[ℝ] E7) (kbStd a) = kbStd a := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := signVecs_prod s hs
  have key := fun {k : ℕ} (idx : Fin k → Fin 7) => pull_elemForm
    ((signIso s).toContinuousLinearEquiv : E7 →L[ℝ] E7) (sgn s) (coord_signIso s) idx
  fin_cases a
  · show pullAlt _ (elemForm ![0, 1, 6]) = elemForm ![0, 1, 6]
    rw [key ![0, 1, 6]]; simp [Fin.prod_univ_succ, h0]
  · show pullAlt _ (elemForm ![0, 2, 4]) = elemForm ![0, 2, 4]
    rw [key ![0, 2, 4]]; simp [Fin.prod_univ_succ, h1]
  · show pullAlt _ (elemForm ![0, 3, 5]) = elemForm ![0, 3, 5]
    rw [key ![0, 3, 5]]; simp [Fin.prod_univ_succ, h2]
  · show pullAlt _ (elemForm ![1, 2, 3]) = elemForm ![1, 2, 3]
    rw [key ![1, 2, 3]]; simp [Fin.prod_univ_succ, h3]
  · show pullAlt _ (elemForm ![1, 4, 5]) = elemForm ![1, 4, 5]
    rw [key ![1, 4, 5]]; simp [Fin.prod_univ_succ, h4]
  · show pullAlt _ (elemForm ![3, 4, 6]) = elemForm ![3, 4, 6]
    rw [key ![3, 4, 6]]; simp [Fin.prod_univ_succ, h5]
  · show pullAlt _ (elemForm ![2, 5, 6]) = elemForm ![2, 5, 6]
    rw [key ![2, 5, 6]]; simp [Fin.prod_univ_succ, h6]

theorem fix_phi_diag (s : Fin 7 → Bool) (hs : s ∈ signVecs) :
    pullAlt ((signIso s).toContinuousLinearEquiv : E7 →L[ℝ] E7) stdPhi = stdPhi := by
  have k := kb_inv_diag s hs
  rw [stdPhi_eq]
  simp only [pullAlt_add, pullAlt_neg, pullAlt_sub, k]

theorem noFixed_aux (u : E7) (h : ∀ s ∈ signVecs, ∀ i, s i = true → E7.coord i (signIso s u) = E7.coord i u) :
    u = 0 := by
  have : ∀ i, ∃ s ∈ signVecs, s i = true := by decide
  apply E7.ext
  intro i
  obtain ⟨s, hs, hi⟩ := this i
  have := h s hs i hi
  rw [coord_signIso] at this
  simp only [sgn, hi, ite_true] at this
  simp only [map_zero]
  linarith

end GroupAux
end Approx
end EinsteinSmallDiameter
