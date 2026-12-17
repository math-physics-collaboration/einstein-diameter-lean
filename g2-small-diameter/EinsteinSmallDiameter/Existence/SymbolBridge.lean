import EinsteinSmallDiameter.Existence.SymbolBridgeAux3

/-!
# The bridge at `φ₀`: the Lean operator of the flat linearised problem equals the table `dTSym6 / 6`

`sb_bridge`: for `ζ : Λ³` and `m : Fin 63`, the `m`-th coefficient of
`symDT φ₀ j ζ = csymPhi0 stdPhi ((coord j).smulRight ζ)` (the `∂ⱼ`-coefficient of
`𝒟_{𝖳,φ₀} = (dη, d(∗𝖲η), 𝔤*(𝖳η))` at the constant structure `φ₀`) is
`∑ₙ dTSym6 j m n / 6 · ζ(e_{tₙ})`, with `tₙ` the increasing triples in lexicographic order and rows
`0..34` (increasing quadruples), `35..55` (increasing quintuples), `56..62` (vector components).
`sbCf`, `sbCg` are the coordinates; `sb_symbol_coords` is the matrix form
`cg ∘ symDT φ₀ j ∘ cf⁻¹ = dTSymbol j` used by `factor_phi0` and `flat_bridge`.
Conventions assumed by the exact symbol check are
proved in `SymbolBridgeAux3.lean`: `starφ stdPhi = ∗₀` (`sb_starφ`), `opSφ/opTφ stdPhi = opS/opT`,
`inner2φ stdPhi = altInner2`, standard `extDeriv` coefficients (`SBIdx.dAlt_sub`), `curryLeft` as first-slot
contraction (`sb_curry_phi`).
-/

open scoped RealInnerProductSpace
open Module exteriorPower TauCeti

namespace EinsteinSmallDiameter
namespace Existence
open G2 E7

/-- The coefficient of `x : Λ⁴ × Λ⁵ × Λ¹` in row `m` (`0..34`: increasing quadruples; `35..55`:
increasing quintuples; `56..62`: the vector components). -/
noncomputable def sbOut (x : Alt 4 × Alt 5 × Alt 1) (m : Fin 63) : ℝ :=
  if h : m.val < 35 then x.1 (fun i => e (sbIdx4.t ⟨m.val, h⟩ i))
  else if h' : m.val < 56 then x.2.1 (fun i => e (sbIdx5.t ⟨m.val - 35, by omega⟩ i))
  else x.2.2 (fun _ => e ⟨m.val - 56, by omega⟩)

theorem sb_vec1_eval (c : Fin 7 → ℝ) (i : Fin 7) : csymVec1 c (fun _ => e i) = c i := by
  simp [csymVec1, ContinuousAlternatingMap.sum_apply, E7.coord_e]

/-- **The bridge (pointwise).** -/
theorem sb_bridge (j : Fin 7) (ζ : Alt 3) (m : Fin 63) :
    sbOut (csymPhi0 stdPhi ((E7.coord j).smulRight ζ)) m =
      ∑ n, (dTSym6 j m n : ℝ) / 6 * ζ (fun i => e (sbIdx3.t n i)) := by
  unfold sbOut
  by_cases h : m.val < 35
  · rw [dif_pos h]
    show csymAlt3 _ _ = _
    rw [sb_block1]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := sb_tab1 j ⟨m.val, h⟩ k
    have h6 : (dTSym6 j m k : ℝ) = 6 * (sbM1 j ⟨m.val, h⟩ k : ℝ) := by exact_mod_cast this.symm
    rw [h6]; ring
  · rw [dif_neg h]
    by_cases h' : m.val < 56
    · rw [dif_pos h']
      show csymAlt4 _ _ = _
      rw [sb_block2]
      refine Finset.sum_congr rfl fun k _ => ?_
      have := sb_tab2 j ⟨m.val - 35, by omega⟩ k
      have e1 : (⟨35 + (m.val - 35), by omega⟩ : Fin 63) = m := Fin.ext (by simp only; omega)
      rw [e1] at this
      rw [← this]
    · rw [dif_neg h']
      show csymVec1 _ _ = _
      rw [sb_vec1_eval, sb_block3]
      refine Finset.sum_congr rfl fun k _ => ?_
      have := sb_tab3 j ⟨m.val - 56, by omega⟩ k
      have e1 : (⟨56 + (m.val - 56), by omega⟩ : Fin 63) = m := Fin.ext (by simp only; omega)
      rw [e1, ← sbM3_eq_g] at this
      have h9 : (dTSym6 j m k : ℝ) = 2 / 3 * (sbM3 j ⟨m.val - 56, by omega⟩ k : ℝ) := by
        have : (3 : ℝ) * (dTSym6 j m k : ℝ) = 2 * (sbM3 j ⟨m.val - 56, by omega⟩ k : ℝ) := by
          exact_mod_cast this.symm
        linarith
      rw [h9]; ring

/-! ### coordinates -/

theorem sb_fd (k : ℕ) : FiniteDimensional ℝ (Alt k) :=
  Module.Finite.equiv (alternatingFormEquiv E7 k)

/-- Coordinates `cf` of `Λ³` (coefficients on increasing triples, lexicographic). -/
noncomputable def sbCf : Alt 3 ≃L[ℝ] EuclideanSpace ℝ (Fin 35) :=
  haveI := sb_fd 3
  (sbIdx3.coefEquiv.toContinuousLinearEquiv).trans (EuclideanSpace.equiv (Fin 35) ℝ).symm

theorem sbCf_apply (ζ : Alt 3) (n : Fin 35) : sbCf ζ n = ζ (fun i => e (sbIdx3.t n i)) := rfl

/-- The coefficient map of `Λ⁴ × Λ⁵ × Λ¹` as a linear map to `ℝ⁶³`. -/
noncomputable def sbCgL : (Alt 4 × Alt 5 × Alt 1) →ₗ[ℝ] (Fin 63 → ℝ) where
  toFun x m := sbOut x m
  map_add' x y := by
    funext m
    simp only [Pi.add_apply]
    unfold sbOut
    by_cases h : (m : ℕ) < 35
    · simp [h]
    · by_cases h' : (m : ℕ) < 56 <;> simp [h, h']
  map_smul' c x := by
    funext m
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    unfold sbOut
    by_cases h : (m : ℕ) < 35
    · simp [h]
    · by_cases h' : (m : ℕ) < 56 <;> simp [h, h']

theorem sbCgL_inj : Function.Injective sbCgL := by
  intro x y hxy
  have hz : ∀ m, sbOut x m = sbOut y m := fun m => congrFun hxy m
  have h1 : x.1 = y.1 := by
    haveI := sb_fd 4
    apply sbIdx4.coefL_inj
    funext n
    have := hz ⟨n.val, by omega⟩
    unfold sbOut at this
    rw [dif_pos n.isLt, dif_pos n.isLt] at this
    exact this
  have h2 : x.2.1 = y.2.1 := by
    apply sbIdx5.coefL_inj
    funext n
    have := hz ⟨35 + n.val, by omega⟩
    unfold sbOut at this
    have a : ¬ (35 + n.val < 35) := by omega
    have b : 35 + n.val < 56 := by have := n.isLt; omega
    simp only [dif_neg a, dif_pos b] at this
    have e1 : (⟨35 + n.val - 35, by omega⟩ : Fin 21) = n := Fin.ext (by simp)
    rw [e1] at this
    exact this
  have h3 : x.2.2 = y.2.2 := by
    apply sbIdx1.coefL_inj
    funext n
    have := hz ⟨56 + n.val, by omega⟩
    unfold sbOut at this
    have a : ¬ (56 + n.val < 35) := by omega
    have b : ¬ (56 + n.val < 56) := by omega
    simp only [dif_neg a, dif_neg b] at this
    have e1 : (⟨56 + n.val - 56, by omega⟩ : Fin 7) = n := Fin.ext (by simp)
    rw [e1] at this
    have e2 : ∀ n : Fin 7, sbIdx1.t n = fun _ => n := by decide
    show x.2.2 (fun i => e (sbIdx1.t n i)) = y.2.2 (fun i => e (sbIdx1.t n i))
    rw [e2]
    exact this
  exact Prod.ext h1 (Prod.ext h2 h3)

noncomputable def sbCgE : (Alt 4 × Alt 5 × Alt 1) ≃ₗ[ℝ] (Fin 63 → ℝ) :=
  LinearEquiv.ofBijective sbCgL ⟨sbCgL_inj, by
    haveI := sb_fd 4; haveI := sb_fd 5; haveI := sb_fd 1
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [Module.finrank_prod, Module.finrank_prod, SBIdx.finrank_alt sbIdx4, SBIdx.finrank_alt sbIdx5,
        SBIdx.finrank_alt sbIdx1]
      simp)).1 sbCgL_inj⟩

/-- Coordinates `cg` of `Λ⁴ × Λ⁵ × Λ¹` (rows: increasing quadruples, quintuples, vector components). -/
noncomputable def sbCg : (Alt 4 × Alt 5 × Alt 1) ≃L[ℝ] EuclideanSpace ℝ (Fin 63) :=
  haveI := sb_fd 4; haveI := sb_fd 5; haveI := sb_fd 1
  (sbCgE.toContinuousLinearEquiv).trans (EuclideanSpace.equiv (Fin 63) ℝ).symm

theorem sbCg_apply (x : Alt 4 × Alt 5 × Alt 1) (m : Fin 63) : sbCg x m = sbOut x m := rfl

/-- **Symbol at `φ₀` in the coordinates `sbCf`, `sbCg`**: `cg (symDT φ₀ j (cf⁻¹ v)) = Aⱼ v` with
`Aⱼ = dTSymbol j` (`dTSym6 j / 6`). -/
theorem sb_symbol_coords (j : Fin 7) (v : EuclideanSpace ℝ (Fin 35)) :
    sbCg (csymSymDT stdPhi j (sbCf.symm v)) =
      Matrix.toEuclideanLin (Matrix.of fun (m : Fin 63) (n : Fin 35) => ((dTSymbol j m n : ℚ) : ℝ)) v := by
  ext m
  rw [sbCg_apply, csym_symDT_eq sb_isPos, sb_bridge]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hv : (sbCf.symm v) (fun i => e (sbIdx3.t n i)) = v n := by
    rw [← sbCf_apply, ContinuousLinearEquiv.apply_symm_apply]
  rw [hv]
  simp only [dTSymbol]
  push_cast
  rfl

end Existence
end EinsteinSmallDiameter
