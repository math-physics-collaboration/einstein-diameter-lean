import EinsteinSmallDiameter.Approx.AtlasModelsLeavesGroupAux2

/-! Group lemma G5: invariant 3-forms are combinations of the seven monomials. -/

open scoped ContDiff Manifold NNReal ENNReal Topology

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence

namespace GroupAux

/-- The coordinate basis of `E7`. -/
noncomputable def e7Basis : Module.Basis (Fin 7) ℝ E7 :=
  Module.Basis.ofEquivFun
    { toFun := fun v i => E7.coord i v
      invFun := fun f => E7.ofFun f
      map_add' := fun u v => by funext i; simp
      map_smul' := fun c u => by funext i; simp
      left_inv := fun v => E7.ofFun_coord v
      right_inv := fun f => by funext i; simp }

theorem e7Basis_apply (i : Fin 7) : e7Basis i = E7.e i := by
  apply E7.ext
  intro j
  simp [e7Basis, Module.Basis.ofEquivFun, E7.e, Pi.single_apply]

theorem signIso_e (s : Fin 7 → Bool) (i : Fin 7) : signIso s (E7.e i) = sgn s i • E7.e i := by
  apply E7.ext
  intro j
  simp only [coord_signIso, E7.coord_smul, E7.coord_e]
  split_ifs with h
  · subst h; simp
  · simp

/-- an invariant form vanishes on a triple whose sign product is `-1`. -/
theorem inv_vanish (c : Alt 3) (s : Fin 7 → Bool)
    (hc : pullAlt ((signIso s).toContinuousLinearEquiv : E7 →L[ℝ] E7) c = c) (i j k : Fin 7) :
    c ![E7.e i, E7.e j, E7.e k] = sgn s i * (sgn s j * sgn s k) * c ![E7.e i, E7.e j, E7.e k] := by
  have h := congrArg (fun w : Alt 3 => w ![E7.e i, E7.e j, E7.e k]) hc
  simp only [pullAlt, ContinuousAlternatingMap.compContinuousLinearMap_apply] at h
  have e1 : (⇑((signIso s).toContinuousLinearEquiv : E7 →L[ℝ] E7) ∘ ![E7.e i, E7.e j, E7.e k])
      = fun r => (![sgn s i, sgn s j, sgn s k] r) • ![E7.e i, E7.e j, E7.e k] r := by
    funext r; fin_cases r <;> exact signIso_e s _
  rw [e1, c.map_smul_univ] at h
  simp [Fin.prod_univ_succ, mul_assoc] at h
  linear_combination -h

theorem sgn_xor (s : Fin 7 → Bool) (i j k : Fin 7)
    (h : xor (s i) (xor (s j) (s k)) = true) : sgn s i * (sgn s j * sgn s k) = -1 := by
  unfold sgn
  cases hi : s i <;> cases hj : s j <;> cases hk : s k <;> simp_all

/-- the sorted triples: either flipped by some sign vector (and no monomial of `kbStd` sees them), or a monomial. -/
theorem sorted_cases : ∀ i j k : Fin 7, i < j → j < k →
    ((∃ s ∈ signVecs, xor (s i) (xor (s j) (s k)) = true) ∧ ∀ a, detInt (mono a) i j k = 0) ∨
    ∃ a, mono a 0 = i ∧ mono a 1 = j ∧ mono a 2 = k := by
  decide +kernel

theorem mono_dual : ∀ a b : Fin 7,
    detInt (mono b) (mono a 0) (mono a 1) (mono a 2) = if b = a then 1 else 0 := by
  decide +kernel

/-- An alternating 3-form vanishing on all increasing basis triples vanishes on all basis triples. -/
theorem vanish_of_sorted (g : Alt 3)
    (h : ∀ i j k : Fin 7, i < j → j < k → g ![E7.e i, E7.e j, E7.e k] = 0) :
    ∀ i j k : Fin 7, g ![E7.e i, E7.e j, E7.e k] = 0 := by
  have s01 : ∀ x y z : E7, g ![x, y, z] = - g ![y, x, z] := by
    intro x y z
    have := g.toAlternatingMap.map_swap ![x, y, z] (show (0 : Fin 3) ≠ 1 by decide)
    have e : (![x, y, z] ∘ Equiv.swap (0 : Fin 3) 1) = ![y, x, z] := by
      funext r; fin_cases r <;> simp [Equiv.swap_apply_of_ne_of_ne]
    rw [e] at this
    have this' : g _ = - g _ := this
    linarith
  have s12 : ∀ x y z : E7, g ![x, y, z] = - g ![x, z, y] := by
    intro x y z
    have := g.toAlternatingMap.map_swap ![x, y, z] (show (1 : Fin 3) ≠ 2 by decide)
    have e : (![x, y, z] ∘ Equiv.swap (1 : Fin 3) 2) = ![x, z, y] := by
      funext r; fin_cases r <;> simp [Equiv.swap_apply_of_ne_of_ne]
    rw [e] at this
    have this' : g _ = - g _ := this
    linarith
  intro i j k
  by_cases hij : i = j
  · subst hij
    exact g.map_eq_zero_of_eq ![E7.e i, E7.e i, E7.e k] (i := 0) (j := 1) rfl (by decide)
  by_cases hjk : j = k
  · subst hjk
    exact g.map_eq_zero_of_eq ![E7.e i, E7.e j, E7.e j] (i := 1) (j := 2) rfl (by decide)
  by_cases hik : i = k
  · subst hik
    exact g.map_eq_zero_of_eq ![E7.e i, E7.e j, E7.e i] (i := 0) (j := 2) rfl (by decide)
  rcases lt_or_gt_of_ne hij with h1 | h1 <;> rcases lt_or_gt_of_ne hjk with h2 | h2 <;>
    rcases lt_or_gt_of_ne hik with h3 | h3
  · exact h i j k h1 h2
  · omega
  · have := h i k j h3 h2; have := s12 (E7.e i) (E7.e j) (E7.e k); linarith
  · have := h k i j h3 h1; have := s12 (E7.e i) (E7.e j) (E7.e k); have := s01 (E7.e i) (E7.e k) (E7.e j)
    linarith
  · have := h j i k h1 h3; have := s01 (E7.e i) (E7.e j) (E7.e k); linarith
  · have := h j k i h2 h3; have := s01 (E7.e i) (E7.e j) (E7.e k); have := s12 (E7.e j) (E7.e i) (E7.e k)
    linarith
  · omega
  · have := h k j i h2 h1; have := s01 (E7.e i) (E7.e j) (E7.e k); have := s12 (E7.e j) (E7.e i) (E7.e k)
    have := s01 (E7.e j) (E7.e k) (E7.e i)
    linarith

/-- An invariant 3-form is the combination of the seven monomials with the coefficients `c(e_a,e_b,e_c)`. -/
theorem kb_expand (c : Alt 3)
    (hc : ∀ s ∈ signVecs,
      pullAlt ((signIso s).toContinuousLinearEquiv : E7 →L[ℝ] E7) c = c) :
    c = ∑ a : Fin 7, c ![E7.e (mono a 0), E7.e (mono a 1), E7.e (mono a 2)] • kbStd a := by
  set g : Alt 3 := c - ∑ a : Fin 7, c ![E7.e (mono a 0), E7.e (mono a 1), E7.e (mono a 2)] • kbStd a
    with hg
  have Z : ∀ i j k : Fin 7, g ![E7.e i, E7.e j, E7.e k] = 0 := by
    apply vanish_of_sorted
    intro i j k hij hjk
    have hval : g ![E7.e i, E7.e j, E7.e k] = c ![E7.e i, E7.e j, E7.e k] -
        ∑ a : Fin 7, c ![E7.e (mono a 0), E7.e (mono a 1), E7.e (mono a 2)] *
          (detInt (mono a) i j k : ℝ) := by
      simp only [hg, ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.sum_apply,
        ContinuousAlternatingMap.smul_apply, kbStd_eq, elemForm_basis, smul_eq_mul]
    rw [hval]
    rcases sorted_cases i j k hij hjk with ⟨⟨s, hs, hx⟩, hz⟩ | ⟨a, h0, h1, h2⟩
    · have h1 := inv_vanish c s (hc s hs) i j k
      rw [sgn_xor s i j k hx] at h1
      have h2 : c ![E7.e i, E7.e j, E7.e k] = 0 := by linarith
      simp [h2, hz]
    · subst h0 h1 h2
      simp [mono_dual]
  have hg0 : g = 0 := by
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    apply Module.Basis.ext_alternating e7Basis
    intro v _
    have : (fun i => e7Basis (v i)) = ![E7.e (v 0), E7.e (v 1), E7.e (v 2)] := by
      funext r; fin_cases r <;> simp [e7Basis_apply]
    simp only [this]
    exact Z _ _ _
  exact sub_eq_zero.mp hg0

end GroupAux
end Approx
end EinsteinSmallDiameter
