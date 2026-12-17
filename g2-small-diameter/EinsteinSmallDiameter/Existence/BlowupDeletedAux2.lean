import Mathlib.GroupTheory.CosetCover
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# Helpers for `BlowupDeletedSteps.lean`: finite covers by affine subspaces

`dB_cover_aff`: if a relatively open ball of an affine subspace `Q` is covered by finitely many affine
subspaces, then `Q` lies in one of them (line trick, then Neumann's coset-cover lemma).
-/

open Set
open scoped Pointwise

namespace EinsteinSmallDiameter
namespace Existence

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- an affine subspace covered by finitely many affine subspaces lies in one of them. -/
theorem dB_cover_all (Q : AffineSubspace ℝ E) (o : E) (ho : o ∈ Q)
    (S : Finset (AffineSubspace ℝ E)) (hcov : ∀ q ∈ Q, ∃ A ∈ S, q ∈ A) :
    ∃ A ∈ S, Q ≤ A := by
  classical
  set D := Q.direction with hD
  let s : Finset (AffineSubspace ℝ E) := S.filter (fun A => ∃ q ∈ Q, q ∈ A)
  let g : AffineSubspace ℝ E → D := fun A =>
    if h : ∃ q ∈ Q, q ∈ A then ⟨h.choose - o, AffineSubspace.vsub_mem_direction h.choose_spec.1 ho⟩
    else 0
  let M : AffineSubspace ℝ E → Submodule ℝ D := fun A => Submodule.comap D.subtype A.direction
  have hg : ∀ A ∈ s, ∃ q ∈ Q, q ∈ A ∧ (g A : E) = q - o := by
    intro A hA
    have h : ∃ q ∈ Q, q ∈ A := (Finset.mem_filter.1 hA).2
    refine ⟨h.choose, h.choose_spec.1, h.choose_spec.2, ?_⟩
    simp [g, h]
  have hcovers : ⋃ i ∈ s, g i +ᵥ (((M i).toAddSubgroup : AddSubgroup D) : Set D) = Set.univ := by
    refine Set.eq_univ_of_forall (fun v => ?_)
    have hv : o + (v : E) ∈ Q := by
      have := AffineSubspace.vadd_mem_of_mem_direction v.2 ho
      simpa [add_comm] using this
    obtain ⟨A, hAS, hvA⟩ := hcov _ hv
    have hAs : A ∈ s := Finset.mem_filter.2 ⟨hAS, _, hv, hvA⟩
    obtain ⟨q, hqQ, hqA, hgq⟩ := hg A hAs
    refine Set.mem_iUnion₂.2 ⟨A, hAs, ?_⟩
    refine ⟨-(g A) + v, ?_, by simp⟩
    show -(g A) + v ∈ ((M A).toAddSubgroup : Set D)
    show ((-(g A) + v : D) : E) ∈ A.direction
    have : ((-(g A) + v : D) : E) = (o + (v : E)) -ᵥ q := by
      simp [hgq]; abel
    rw [this]
    exact AffineSubspace.vsub_mem_direction hvA hqA
  obtain ⟨k, hks, hfi⟩ := AddSubgroup.exists_finiteIndex_of_leftCoset_cover hcovers
  have hMk : M k = ⊤ := by
    by_contra hne
    have : Finite (D ⧸ M k) := AddSubgroup.finite_quotient_of_finiteIndex (H := (M k).toAddSubgroup)
    have : Nontrivial (D ⧸ M k) := Submodule.Quotient.nontrivial_iff.mpr hne
    have : Infinite (D ⧸ M k) := Module.Free.infinite ℝ (D ⧸ M k)
    exact not_finite (D ⧸ M k)
  obtain ⟨q0, hq0Q, hq0A, -⟩ := hg k hks
  refine ⟨k, (Finset.mem_filter.1 hks).1, fun q hq => ?_⟩
  have hqd : q -ᵥ q0 ∈ D := AffineSubspace.vsub_mem_direction hq hq0Q
  have h1 : (⟨q -ᵥ q0, hqd⟩ : D) ∈ M k := by rw [hMk]; trivial
  have h2 : q -ᵥ q0 ∈ k.direction := h1
  exact (AffineSubspace.vsub_right_mem_direction_iff_mem hq0A q).1 h2

/-- a piece of an affine subspace (relatively open ball) covered by finitely many affine subspaces:
the whole subspace lies in one of them. -/
theorem dB_cover_aff (Q : AffineSubspace ℝ E) (o : E) (ho : o ∈ Q) (ρ : ℝ) (hρ : 0 < ρ)
    (S : Finset (AffineSubspace ℝ E)) (hcov : ∀ q ∈ Q, dist q o < ρ → ∃ A ∈ S, q ∈ A) :
    ∃ A ∈ S, Q ≤ A := by
  classical
  refine dB_cover_all Q o ho S (fun q hq => ?_)
  set c : ℝ := ‖q - o‖ with hc
  have hc0 : 0 ≤ c := norm_nonneg _
  set ε : ℝ := min 1 (ρ / (c + 1)) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεc : ε * c < ρ := by
    have h1 : ε ≤ ρ / (c + 1) := min_le_right _ _
    have h2 : ε * c ≤ ρ / (c + 1) * c := by gcongr
    have h3 : ρ / (c + 1) * c < ρ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  let t : ℕ → ℝ := fun k => ε / ((k : ℝ) + 1)
  have ht0 : ∀ k, 0 < t k := fun k => by positivity
  have ht1 : ∀ k, t k ≤ ε := fun k => by
    show ε / ((k : ℝ) + 1) ≤ ε
    rw [div_le_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have htinj : Function.Injective t := by
    intro a b hab
    have : (a : ℝ) + 1 = (b : ℝ) + 1 := by
      have h := hab
      simp only [t] at h
      field_simp at h
      linarith
    exact_mod_cast (add_right_cancel this)
  have hqo : q -ᵥ o ∈ Q.direction := AffineSubspace.vsub_mem_direction hq ho
  let y : ℕ → E := fun k => o + t k • (q - o)
  have hyQ : ∀ k, y k ∈ Q := by
    intro k
    have := AffineSubspace.vadd_mem_of_mem_direction (Q.direction.smul_mem (t k) hqo) ho
    simpa [y, add_comm] using this
  have hyd : ∀ k, dist (y k) o < ρ := by
    intro k
    simp only [y, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (ht0 k)]
    calc t k * ‖q - o‖ ≤ ε * c := by gcongr; exact ht1 k
      _ < ρ := hεc
  choose A hAS hyA using fun k => hcov (y k) (hyQ k) (hyd k)
  let f : ℕ → S := fun k => ⟨A k, hAS k⟩
  obtain ⟨a, b, hab, hfab⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hAab : A a = A b := congrArg Subtype.val hfab
  have hya : y a ∈ A a := hyA a
  have hyb : y b ∈ A a := hAab ▸ hyA b
  have hdir : (t b - t a) • (q - o) ∈ (A a).direction := by
    have := AffineSubspace.vsub_mem_direction hyb hya
    convert this using 1
    simp only [y, vsub_eq_sub]
    rw [sub_smul]; abel
  have hne : t b - t a ≠ 0 := sub_ne_zero.2 (fun h => hab (htinj h.symm))
  have hdir2 : (q - o) ∈ (A a).direction := by
    have := (A a).direction.smul_mem (t b - t a)⁻¹ hdir
    rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
  refine ⟨A a, Finset.mem_of_subset (le_refl _) (hAS a), ?_⟩
  refine (AffineSubspace.vsub_right_mem_direction_iff_mem hya q).1 ?_
  have : q -ᵥ y a = (1 - t a) • (q - o) := by
    simp only [y, vsub_eq_sub]; rw [sub_smul, one_smul]; abel
  rw [this]
  exact (A a).direction.smul_mem _ hdir2

end
end Existence
end EinsteinSmallDiameter
