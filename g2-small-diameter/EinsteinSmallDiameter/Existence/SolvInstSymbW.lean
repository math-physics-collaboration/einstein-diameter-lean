import EinsteinSmallDiameter.Existence.SolvInstOpsAux2bW

open Bundle Set Filter TauCeti
open scoped Manifold ContDiff Topology

/-!
# Wedge bookkeeping for the symbol of the transpose of `d`

`wpair` identities modulo `castDeg` (associativity, graded commutativity) and `wpair_symbol_d`: the sign
identity `(-1)^(k+1) ν(v ∧ (ξ ∧ β)) = -ν((ξ ∧ v) ∧ β)` behind `σ(dᵗ)(ξ) = -σ(d)(ξ)ᵗ`
(used by `SolvInstSymbD.lean`).
-/

namespace EinsteinSmallDiameter.Existence.SolvOpsAux
open ContinuousAlternatingMap Module

section Wedge
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]

/-- `castDeg` in the left factor of `wpair` can be pulled out. -/
theorem castDeg_wpair_left {k k' l : ℕ} (h : k = k') (a : V [⋀^Fin k]→L[ℝ] ℝ)
    (b : V [⋀^Fin l]→L[ℝ] ℝ) :
    wpair (castDeg h a) b = castDeg (by omega) (wpair a b) := by
  subst h; rfl

/-- `castDeg` in the right factor of `wpair` can be pulled out. -/
theorem castDeg_wpair_right {k l l' : ℕ} (h : l = l') (a : V [⋀^Fin k]→L[ℝ] ℝ)
    (b : V [⋀^Fin l]→L[ℝ] ℝ) :
    wpair a (castDeg h b) = castDeg (by omega) (wpair a b) := by
  subst h; rfl

/-- Two `castDeg` compose. -/
theorem castDeg_castDeg {n n' n'' : ℕ} (h : n = n') (h' : n' = n'') (γ : V [⋀^Fin n]→L[ℝ] ℝ) :
    castDeg h' (castDeg h γ) = castDeg (h.trans h') γ := by
  subst h; subst h'; rfl

/-- `castDeg` commutes with scalars. -/
theorem castDeg_smul' {n n' : ℕ} (h : n = n') (c : ℝ) (γ : V [⋀^Fin n]→L[ℝ] ℝ) :
    castDeg h (c • γ) = c • castDeg h γ := castDeg_smul h c γ

/-- Associativity of `wpair` up to `castDeg`. -/
theorem wpair_assoc_cast {k l m : ℕ} (a : V [⋀^Fin k]→L[ℝ] ℝ) (b : V [⋀^Fin l]→L[ℝ] ℝ)
    (c : V [⋀^Fin m]→L[ℝ] ℝ) :
    wpair (wpair a b) c = castDeg (Nat.add_assoc k l m).symm (wpair a (wpair b c)) := by
  ext u
  rw [castDeg_apply]
  exact pairedWedge_mul_assoc a b c u

/-- Graded commutativity of `wpair` up to `castDeg`. -/
theorem wpair_comm_cast {k l : ℕ} (a : V [⋀^Fin k]→L[ℝ] ℝ) (b : V [⋀^Fin l]→L[ℝ] ℝ) :
    wpair a b = (-1 : ℝ) ^ (k * l) • castDeg (Nat.add_comm l k) (wpair b a) := by
  ext u
  rw [ContinuousAlternatingMap.smul_apply, castDeg_apply]
  exact pairedWedge_comm (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (fun a b => mul_comm a b) a b u


/-- `castDeg` along `n = n` is the identity. -/
theorem castDeg_rfl {n : ℕ} (h : n = n) (γ : V [⋀^Fin n]→L[ℝ] ℝ) : castDeg h γ = γ := rfl

/-- Inverting `castDeg`. -/
theorem eq_castDeg_iff {n n' : ℕ} (h : n = n') (a : V [⋀^Fin n']→L[ℝ] ℝ) (b : V [⋀^Fin n]→L[ℝ] ℝ) :
    a = castDeg h b ↔ castDeg h.symm a = b := by
  subst h; rfl

/-- `wpair` is homogeneous in the left factor. -/
theorem wpair_smul_left {k l : ℕ} (c : ℝ) (a : V [⋀^Fin k]→L[ℝ] ℝ) (b : V [⋀^Fin l]→L[ℝ] ℝ) :
    wpair (c • a) b = c • wpair a b := by
  simp only [wpair, ContinuousAlternatingMap.pairedWedge_smul_left]

/-- Associativity of `wpair`, other direction. -/
theorem wpair_assoc_cast' {k l m : ℕ} (a : V [⋀^Fin k]→L[ℝ] ℝ) (b : V [⋀^Fin l]→L[ℝ] ℝ)
    (c : V [⋀^Fin m]→L[ℝ] ℝ) :
    wpair a (wpair b c) = castDeg (Nat.add_assoc k l m) (wpair (wpair a b) c) := by
  rw [wpair_assoc_cast, castDeg_castDeg]
  rfl

/-- The sign identity behind `σ(Pᵗ) = -σᵗ` for `d`. -/
theorem wpair_symbol_d {k j : ℕ} (hkj : k + j = 6) (ξ : V [⋀^Fin 1]→L[ℝ] ℝ)
    (v : V [⋀^Fin k]→L[ℝ] ℝ) (β : V [⋀^Fin j]→L[ℝ] ℝ) {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (ν : (V [⋀^Fin 7]→L[ℝ] ℝ) →ₗ[ℝ] Z) :
    ((-1 : ℝ) ^ (k + 1)) • ν (castDeg (by omega : k + (j + 1) = 7)
        (wpair v (castDeg (Nat.add_comm 1 j) (wpair ξ β)))) =
      -(ν (castDeg (by omega : k + 1 + j = 7)
        (wpair (castDeg (Nat.add_comm 1 k) (wpair ξ v)) β))) := by
  have e1 : castDeg (by omega : k + (j + 1) = 7) (wpair v (castDeg (Nat.add_comm 1 j) (wpair ξ β))) =
      ((-1 : ℝ) ^ k) • castDeg (by omega : 1 + (k + j) = 7) (wpair ξ (wpair v β)) := by
    rw [castDeg_wpair_right, castDeg_castDeg, wpair_assoc_cast' v ξ β, castDeg_castDeg,
      wpair_comm_cast v ξ, wpair_smul_left, castDeg_wpair_left, wpair_assoc_cast ξ v β]
    simp only [castDeg_smul, castDeg_castDeg, mul_one]
  have e2 : castDeg (by omega : k + 1 + j = 7) (wpair (castDeg (Nat.add_comm 1 k) (wpair ξ v)) β) =
      castDeg (by omega : 1 + (k + j) = 7) (wpair ξ (wpair v β)) := by
    rw [castDeg_wpair_left, castDeg_castDeg, wpair_assoc_cast ξ v β, castDeg_castDeg]
  have e3 : ((-1 : ℝ) ^ (k + 1)) * (-1) ^ k = -1 := by
    rw [pow_succ, mul_comm ((-1 : ℝ) ^ k) (-1), mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp
  rw [e1, e2, map_smul, smul_smul, e3, neg_one_smul]
end Wedge
end EinsteinSmallDiameter.Existence.SolvOpsAux
