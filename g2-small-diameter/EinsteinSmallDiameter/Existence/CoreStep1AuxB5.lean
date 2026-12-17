import EinsteinSmallDiameter.Existence.CoreStep1AuxB3

/-!
# Top-form step: `codiff1 = T(X₀,X₁,X₂,ιF₀..ιF₃)` (helper of `CoreStep1.lean`)
-/

open scoped ContDiff Manifold Topology InnerProductSpace
open Set Bundle
namespace EinsteinSmallDiameter
namespace Existence
namespace CoreStep1AuxB
open Construction CoreProduct CoreFrame G2
local notation "𝓘₇" => 𝓘(ℝ, E7)
variable (Y : CoreY)

theorem top_star (β : Alt 7) (h : 7 + 0 = Module.finrank ℝ E7) :
    o7.formHodgeStar h β ![] = -β (fun i => E7.e i) := by
  have hv : β = (-β (fun i => E7.e i)) • o7.volumeFormL := by
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    have h1 := β.toAlternatingMap.eq_smul_basis_det eb.toBasis
    have h2 : o7.volumeForm = -eb.toBasis.det := vol_o7
    have hb : (⇑eb.toBasis) = fun i => E7.e i := by funext i; simp [eb_apply]
    rw [hb] at h1
    ext v
    have := congrArg (fun g => g v) h1
    simp only [AlternatingMap.smul_apply, smul_eq_mul] at this
    simp only [ContinuousAlternatingMap.coe_toAlternatingMap, ContinuousAlternatingMap.smul_apply,
      Orientation.volumeFormL_apply, h2, AlternatingMap.neg_apply, smul_eq_mul]
    simpa using this
  conv_lhs => rw [hv, map_smul, Orientation.formHodgeStar_volumeFormL]
  simp

theorem alt7_comp (p : E3 × Y.ah.Y) (T : Alt 7) (τ : Fin 7 → Fin 7) :
    T (fun i => Ef Y p (τ i)) = (sgn τ : ℝ) * T (Ef Y p) := by
  by_cases h : Function.Bijective τ
  · have h1 := T.toAlternatingMap.map_perm (Ef Y p) (Equiv.ofBijective τ h)
    have h3 : ((Ef Y p) ∘ ⇑(Equiv.ofBijective τ h)) = fun i => Ef Y p (τ i) := rfl
    rw [h3] at h1
    have h4 : T.toAlternatingMap (fun i => Ef Y p (τ i)) = T (fun i => Ef Y p (τ i)) := rfl
    rw [h4] at h1
    rw [h1, sgn, dif_pos h]
    simp [Units.smul_def]
  · have hni : ¬ Function.Injective τ := fun hi => h ⟨hi, Finite.injective_iff_surjective.1 hi⟩
    simp only [Function.Injective, not_forall] at hni
    obtain ⟨a, b, hab, hne⟩ := hni
    have : T (fun i => Ef Y p (τ i)) = 0 :=
      T.map_eq_zero_of_eq (fun i => Ef Y p (τ i)) (by simp only [hab]) hne
    rw [this, sgn, dif_neg h]; simp

theorem Xi_symm_frame (q : E3 × Y.ah.Y) :
    (fun i => (adaptedMap Y q).symm (E7.e i)) =
      fun i => (![1, 1, 1, 1, -1, -1, -1] : Fin 7 → ℝ) i •
        Ef Y q ((![0, 1, 3, 5, 4, 6, 2] : Fin 7 → Fin 7) i) := by
  have s4 : (adaptedMap Y q).symm (E7.e 4) = (-1 : ℝ) • incYL (Fv Y q.2 1) :=
    symm_eq_of _ (by rw [map_smul, Xi_F1]; simp)
  have s5 : (adaptedMap Y q).symm (E7.e 5) = (-1 : ℝ) • incYL (Fv Y q.2 3) :=
    symm_eq_of _ (by rw [map_smul, Xi_F3]; simp)
  have s6 : (adaptedMap Y q).symm (E7.e 6) = (-1 : ℝ) • Xv 2 :=
    symm_eq_of _ (by rw [map_smul, Xi_X2]; simp)
  funext i
  fin_cases i
  · simpa [Ef] using symm_eq_of _ (Xi_X0 Y q)
  · simpa [Ef] using symm_eq_of _ (Xi_X1 Y q)
  · simpa [Ef] using symm_eq_of _ (Xi_F0 Y q)
  · simpa [Ef] using symm_eq_of _ (Xi_F2 Y q)
  · simpa [Ef] using s4
  · simpa [Ef] using s5
  · simpa [Ef] using s6

theorem codiff1_eq_T (f : E3 × Y.ah.Y → ℝ) (q : E3 × Y.ah.Y) :
    codiff1 (phiN Y) (dfF Y f) q =
      atPoint (contractX Y 2 (contractX Y 1 (contractX Y 0 (TauCeti.mextDeriv (kap Y f))))) q (vF Y q) := by
  unfold codiff1
  set T := atPoint (k := 7) (TauCeti.mextDeriv (kap Y f)) q with hT
  have e1 : starφ (phiN Y q) seven_add_zero T ![] = -T (fun i => (adaptedMap Y q).symm (E7.e i)) := by
    rw [starφ_phiN Y q seven_add_zero, pullAlt_apply]
    have : (fun i : Fin 0 => (adaptedMap Y q : E7 →L[ℝ] E7) (![] i)) = ![] := Subsingleton.elim _ _
    rw [this, top_star]
    simp
  have e2 : T (fun i => (adaptedMap Y q).symm (E7.e i)) =
      T (Ef Y q) := by
    rw [Xi_symm_frame]
    have h' : T (fun i => (![1, 1, 1, 1, -1, -1, -1] : Fin 7 → ℝ) i •
        Ef Y q ((![0, 1, 3, 5, 4, 6, 2] : Fin 7 → Fin 7) i)) =
        (∏ i, (![1, 1, 1, 1, -1, -1, -1] : Fin 7 → ℝ) i) •
          T (fun i => Ef Y q ((![0, 1, 3, 5, 4, 6, 2] : Fin 7 → Fin 7) i)) :=
      AlternatingMap.map_smul_univ T.toAlternatingMap _ _
    rw [h', alt7_comp]
    have hs : sgn (![0, 1, 3, 5, 4, 6, 2] : Fin 7 → Fin 7) = -1 := by decide
    rw [hs]
    simp [Fin.prod_univ_seven]
  refine Eq.trans (congrArg Neg.neg e1) ?_
  rw [neg_neg, e2]
  rfl

end CoreStep1AuxB
end Existence
end EinsteinSmallDiameter
