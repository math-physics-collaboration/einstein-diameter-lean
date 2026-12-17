import EinsteinSmallDiameter.Existence.JetIdentityTab

/-!
# First-jet identity at `φ₀` (assembly of the generated tables of `JetIdentityTab.lean`)

`ji_phi0_basis`: for `Z = e_m` and the jet `(coord j) ⊗ ζ`,
`(ι_Z φ₀) ∧ [d(DΘ ζ)-block] + (ι_Z ψ₀) ∧ [dζ-block] = 0`, where the blocks are the components of
`csymPhi0 φ₀`. Proof: `α ∧ β = ⟨α, ⋆β⟩ vol` (`ji_wedge_eval`), coefficients through `sb_bridge`,
the integer identity `ji_tab`.
-/

open TauCeti
namespace EinsteinSmallDiameter
namespace Existence
open G2 E7

theorem ji_wedge_eval {k l : ℕ} (hkl : k + l = 7) (hlk : l + k = 7)
    (α : E7 [⋀^Fin k]→L[ℝ] ℝ) (β : E7 [⋀^Fin l]→L[ℝ] ℝ) (v : Fin (k + l) → E7) :
    α.wedge β v = alternatingFormInner E7 k α (o7.formHodgeStar (deg7 hlk) β) *
      o7.volumeForm (v ∘ finCongr hkl.symm) := by
  have hβ : β = o7.formHodgeStar (deg7 hkl) (o7.formHodgeStar (deg7 hlk) β) := by
    rw [Orientation.formHodgeStar_formHodgeStar o7 (deg7 hlk) (deg7 hkl) β]
    have : Even (l * k) := by
      rw [Nat.even_mul, Nat.even_iff, Nat.even_iff]; omega
    rw [this.neg_one_pow]; simp
  have h := o7.wedge_formHodgeStar_apply (deg7 hkl) α (o7.formHodgeStar (deg7 hlk) β) v
  rw [← hβ] at h
  exact h

theorem ji_alg {P A K : ℕ} (a : Fin A → ℤ) (S : Fin P → Fin A → ℤ) (T : Fin P → Fin K → ℤ)
    (ζ : Fin K → ℝ) :
    ∑ i : Fin A, (a i : ℝ) * ∑ p : Fin P, (S p i : ℝ) * ∑ k : Fin K, (T p k : ℝ) / 6 * ζ k =
      ∑ k : Fin K, ((∑ p : Fin P, (∑ i : Fin A, a i * S p i) * T p k : ℤ) : ℝ) / 6 * ζ k := by
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem ji_hP2 (j : Fin 7) (ζ : Alt 3) (p : Fin 21) :
    (csymPhi0 stdPhi ((E7.coord j).smulRight ζ)).2.1 (fun i => e (sbIdx5.t p i)) =
      ∑ k, (jiT5 j p k : ℝ) / 6 * ζ (fun i => e (sbIdx3.t k i)) := by
  have h := sb_bridge j ζ ⟨35 + p.val, by have := p.isLt; omega⟩
  unfold sbOut at h
  have h1 : ¬ (35 + p.val < 35) := by omega
  have h2 : 35 + p.val < 56 := by have := p.isLt; omega
  rw [dif_neg h1, dif_pos h2] at h
  have e1 : (⟨35 + p.val - 35, by omega⟩ : Fin 21) = p := Fin.ext (by simp)
  simp only [e1] at h
  exact h

theorem ji_hP1 (j : Fin 7) (ζ : Alt 3) (q : Fin 35) :
    (csymPhi0 stdPhi ((E7.coord j).smulRight ζ)).1 (fun i => e (sbIdx4.t q i)) =
      ∑ k, (jiT4 j q k : ℝ) / 6 * ζ (fun i => e (sbIdx3.t k i)) := by
  have h := sb_bridge j ζ ⟨q.val, by have := q.isLt; omega⟩
  unfold sbOut at h
  rw [dif_pos q.isLt] at h
  exact h


theorem ji_Theta_std : Theta stdPhi = psi0 := by
  unfold Theta
  rw [stdPsi_eq_psi0]
  exact pullAlt_psi0_of_pullAlt_phi0 _ sb_frame_fix

theorem ji_curry_psi (m : Fin 7) (n : Fin 35) :
    (psi0.curryLeft (e m)) (fun i => e (sbIdx3.t n i)) = (sbPsi m n : ℝ) := by
  show iotaPsi m (fun i => e (sbIdx3.t n i)) = _
  rw [sb_vec3, iotaPsi_e]; rfl

theorem ji_phi0_basis (m j : Fin 7) (ζ : Alt 3) :
    (ContinuousAlternatingMap.wedge (stdPhi.curryLeft (e m))
        (csymPhi0 stdPhi ((E7.coord j).smulRight ζ)).2.1 : Alt 7) +
      (ContinuousAlternatingMap.wedge ((Theta stdPhi).curryLeft (e m))
        (csymPhi0 stdPhi ((E7.coord j).smulRight ζ)).1 : Alt 7) = 0 := by
  ext v
  simp only [ContinuousAlternatingMap.add_apply]
  rw [ji_wedge_eval (k := 2) (l := 5) rfl rfl, ji_wedge_eval (k := 3) (l := 4) rfl rfl,
    ← add_mul]
  have hc1 : alternatingFormInner E7 2 (stdPhi.curryLeft (e m))
      (o7.formHodgeStar (deg7 (rfl : 5 + 2 = 7))
        (csymPhi0 stdPhi ((E7.coord j).smulRight ζ)).2.1) =
      ∑ k, ((∑ p, jiR5d m p * jiT5 j p k : ℤ) : ℝ) / 6 * ζ (fun i => e (sbIdx3.t k i)) := by
    rw [sbIdx2.inner_sb]
    simp only [sb_curry_phi, sb_star52, ji_hP2, sbphi2_eq, sbSg52_eq]
    rw [ji_alg (fun a => sbPhi2d m a) (fun p a => sbSg52d p a) (fun p k => jiT5 j p k)
      (fun k => ζ (fun i => e (sbIdx3.t k i)))]
    simp only [ji_R5_eq]
  have hc2 : alternatingFormInner E7 3 ((Theta stdPhi).curryLeft (e m))
      (o7.formHodgeStar (deg7 (rfl : 4 + 3 = 7))
        (csymPhi0 stdPhi ((E7.coord j).smulRight ζ)).1) =
      ∑ k, ((∑ q, jiR4d m q * jiT4 j q k : ℤ) : ℝ) / 6 * ζ (fun i => e (sbIdx3.t k i)) := by
    rw [ji_Theta_std, sbIdx3.inner_sb]
    simp only [ji_curry_psi]
    have hs : ∀ n : Fin 35, o7.formHodgeStar (deg7 (rfl : 4 + 3 = 7))
        (csymPhi0 stdPhi ((E7.coord j).smulRight ζ)).1 (fun i => e (sbIdx3.t n i)) =
        ∑ q : Fin 35, (sbSg43 q n : ℝ) * (csymPhi0 stdPhi ((E7.coord j).smulRight ζ)).1
          (fun i => e (sbIdx4.t q i)) := fun n =>
      sbIdx4.star_sg sbIdx3 (rfl : 4 + 3 = 7) _ n
    simp only [hs, ji_hP1]
    rw [ji_alg (fun n => sbPsi m n) (fun q n => sbSg43 q n) (fun q k => jiT4 j q k)
      (fun k => ζ (fun i => e (sbIdx3.t k i)))]
    simp only [ji_R4_eq]
  rw [hc1, hc2, ← Finset.sum_add_distrib]
  have h0 : ∀ k : Fin 35, ((∑ p, jiR5d m p * jiT5 j p k : ℤ) : ℝ) / 6 * ζ (fun i => e (sbIdx3.t k i)) +
      ((∑ q, jiR4d m q * jiT4 j q k : ℤ) : ℝ) / 6 * ζ (fun i => e (sbIdx3.t k i)) = 0 := by
    intro k
    have := ji_tab j m k
    have h' : ((∑ p, jiR5d m p * jiT5 j p k : ℤ) : ℝ) + ((∑ q, jiR4d m q * jiT4 j q k : ℤ) : ℝ) = 0 := by
      exact_mod_cast this
    linear_combination (ζ (fun i => e (sbIdx3.t k i)) / 6) * h'
  simp only [h0, Finset.sum_const_zero, zero_mul]
  rfl

end Existence

end EinsteinSmallDiameter
