import EinsteinSmallDiameter.Existence.CorePi7
import EinsteinSmallDiameter.Existence.CoreStep1HarmFrame
import EinsteinSmallDiameter.Existence.CorePi7Aux1
/-!
# Helper of `CoreVectorV.lean`: the pointwise G₂ algebra of lemma V4 (`wedge_phi_zero_of_dhat`)

`v4_std`: at `φ₀`, `⟨ι_{eₘ}ψ, 𝖲σ⟩ = 0 ∀m ⇒ σ ∧ φ = 0`; `v4_gen`: the same at any positive 3-form
`w` (transport by `frame w`).
-/

open scoped ContDiff Manifold Topology
open Set Bundle
namespace EinsteinSmallDiameter
namespace Existence
namespace CoreVectorVAux2
open Construction CoreProduct CoreHodgeN G2 E7 CoreStep1Harm CorePi7Aux1 CoreStep1HarmPt

theorem v4_std (σ₀ : Alt 3)
    (h : ∀ m : Fin 7, TauCeti.alternatingFormInner E7 3 (psi0.curryLeft (e m)) (opS σ₀) *
      o7.volumeForm ((fun i => e i) ∘ finCongr ((deg7 (show 3 + 4 = 7 from rfl)).trans (Fact.out)).symm) = 0) :
    wedgeN (show 3 + 3 = 6 from rfl) σ₀ phi0 = 0 := by
  have hm : ∀ m : Fin 7, altInner3 σ₀ (iotaPsi m) = 0 := by
    intro m
    have h1 := h m
    have hv : (fun i => e i) ∘ finCongr ((deg7 (show 3 + 4 = 7 from rfl)).trans (Fact.out)).symm
        = ![e 0, e 1, e 2, e 3, e 4, e 5, e 6] := by
      funext i; fin_cases i <;> rfl
    rw [hv, vol_o7_e, mul_neg_one, neg_eq_zero, ← altInner3_eq_formInner] at h1
    have h2 : altInner3 (iotaPsi m) (opS σ₀) = altInner3 σ₀ (iotaPsi m) := by
      unfold opS
      rw [cfa_altInner3_add_right, cfa_altInner3_add_right, cfa_altInner3_smul_right,
        cfa_altInner3_smul_right]
      unfold pi1
      rw [cfa_altInner3_smul_right, altInner3_iotaPsi_phi0, cfa_altInner3_comm (iotaPsi m) (pi7 σ₀),
        altInner3_pi7_iotaPsi, cfa_altInner3_comm (iotaPsi m) (-σ₀)]
      have hn : altInner3 (-σ₀) (iotaPsi m) = - altInner3 σ₀ (iotaPsi m) := by
        have := altInner3_smul_left (-1) σ₀ (iotaPsi m)
        rw [neg_one_smul ℝ σ₀] at this
        linarith
      rw [hn]; ring
    have h1' : altInner3 (iotaPsi m) (opS σ₀) = 0 := h1
    linarith
  rw [wedge_phi0_eq_star]
  have hz : cfaNu σ₀ = 0 := by
    apply E7.ext
    intro a
    rw [cfaNu_coord, hm a]
    rfl
  rw [hz]
  have hf : flat (0 : E7) = 0 := by ext v; simp [flat]
  rw [hf, map_zero]

theorem pc_gen {k : ℕ} (A : E7 ≃L[ℝ] E7) (f : Alt (k + 1)) (Z : E7) :
    (pullAlt (A : E7 →L[ℝ] E7) f).curryLeft (A.symm Z) =
      pullAlt (A : E7 →L[ℝ] E7) (f.curryLeft Z) := by
  rw [pullAlt_curryLeft]
  have h3 : (A : E7 →L[ℝ] E7) (A.symm Z) = Z := A.apply_symm_apply _
  rw [h3]

theorem pc4' (A : E7 ≃L[ℝ] E7) (f : Alt 4) (Z : E7) :
    (pullAlt (A : E7 →L[ℝ] E7) f).curryLeft (A.symm Z) =
      pullAlt (A : E7 →L[ℝ] E7) (f.curryLeft Z) :=
  pc_gen (k := 3) A f Z

theorem pc4 (A : E7 ≃L[ℝ] E7) (m : Fin 7) :
    (pullAlt (A : E7 →L[ℝ] E7) psi0).curryLeft (A.symm (e m)) =
      pullAlt (A : E7 →L[ℝ] E7) (psi0.curryLeft (e m)) :=
  pc4' A psi0 (e m)

theorem vol_aux (A : E7 ≃L[ℝ] E7) :
    pullAlt (A : E7 →L[ℝ] E7) (AlternatingMap.toContinuousAlternatingMap o7.volumeForm)
      (fun i => A.symm (E7.e i)) = -1 := by
  have h1 : (fun i => (A : E7 →L[ℝ] E7) (A.symm (E7.e i))) = fun i => E7.e i :=
    funext fun i => A.apply_symm_apply _
  have h2 : (fun i => E7.e i) = ![e 0, e 1, e 2, e 3, e 4, e 5, e 6] := by
    funext i; fin_cases i <;> rfl
  rw [pullAlt_apply]
  have h5 : (AlternatingMap.toContinuousAlternatingMap o7.volumeForm) (fun i => (A : E7 →L[ℝ] E7) (A.symm (E7.e i))) = o7.volumeForm (fun i => (A : E7 →L[ℝ] E7) (A.symm (E7.e i))) := rfl
  rw [h5, h1, h2, vol_o7_e]

theorem tr_aux (T D : ℝ) (hD : D = -1) (h : T / D = 0) : T = 0 := by
  subst hD; simpa using h

theorem v4_gen (w : Alt 3) (hw : IsPositive w) (σ : Alt 3)
    (h : ∀ Z, topRatio w (((Theta w).curryLeft Z).wedge
      (starφ w three_add_four (opSφ w σ))) = 0) :
    σ.wedge w = 0 := by
  have hw' : w = pullAlt ((frame w : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) phi0 := by
    have := frame_spec hw
    rwa [stdPhi_eq_phi0] at this
  have hT : Theta w = pullAlt ((frame w : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) psi0 := by
    unfold Theta; rw [stdPsi_eq_psi0]
  have hvol : volφ w (fun i => (frame w).symm (E7.e i)) = -1 := vol_aux (frame w)
  unfold topRatio at h
  have e2 : ∀ τ : Alt 3, starφ w three_add_four (opSφ w τ) = pullAlt ((frame w : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
      (o7.formHodgeStar (deg7 (show 3 + 4 = 7 from rfl))
        (opS (pullAlt (((frame w).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) τ))) := by
    intro τ
    unfold starφ opSφ transport3
    rw [pullAlt_symm_pullAlt]
  generalize frame w = A at hw' hT hvol e2 h
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀ : Alt 3, σ₀ = pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) σ := ⟨_, rfl⟩
  have hm : ∀ m : Fin 7, TauCeti.alternatingFormInner E7 3 (psi0.curryLeft (e m)) (opS σ₀) *
      o7.volumeForm ((fun i => e i) ∘ finCongr ((deg7 (show 3 + 4 = 7 from rfl)).trans (Fact.out)).symm) = 0 := by
    intro m
    have h1 := tr_aux _ _ hvol (h (A.symm (e m)))
    have e1 : (Theta w).curryLeft (A.symm (e m)) = pullAlt (A : E7 →L[ℝ] E7) (psi0.curryLeft (e m)) := by
      rw [hT]; exact pc4 A m
    have h4 : (fun i => (A : E7 →L[ℝ] E7) (A.symm (E7.e i))) = fun i => E7.e i :=
      funext fun i => A.apply_symm_apply _
    have h5 : ∀ T : Alt (3 + 4), T = (psi0.curryLeft (e m)).wedge
        (o7.formHodgeStar (deg7 (show 3 + 4 = 7 from rfl)) (opS σ₀)) →
        T (fun i => e i) = TauCeti.alternatingFormInner E7 3 (psi0.curryLeft (e m)) (opS σ₀) *
      o7.volumeForm ((fun i => e i) ∘ finCongr ((deg7 (show 3 + 4 = 7 from rfl)).trans (Fact.out)).symm) := by
      intro T hT
      subst hT
      exact o7.wedge_formHodgeStar_apply _ _ _ _
    obtain ⟨T, hTdef⟩ : ∃ T : Alt (3 + 4), T = (psi0.curryLeft (e m)).wedge
        (o7.formHodgeStar (deg7 (show 3 + 4 = 7 from rfl)) (opS σ₀)) := ⟨_, rfl⟩
    have hrel : ((Theta w).curryLeft (A.symm (e m))).wedge (starφ w three_add_four (opSφ w σ)) =
        pullAlt (A : E7 →L[ℝ] E7) T := by
      rw [e1, e2, ← hσ₀, hTdef, pullAlt_wedge']
    rw [hrel, pullAlt_apply, h4] at h1
    exact (h5 T hTdef).symm.trans h1
  have key := v4_std _ hm
  have hσ : σ = pullAlt (A : E7 →L[ℝ] E7) σ₀ := by
    rw [hσ₀]; exact (pullAlt_pullAlt_symm _ _).symm
  rw [hσ, hw', ← pullAlt_wedge']
  have : (wedgeN (show 3 + 3 = 6 from rfl) σ₀ phi0) = σ₀.wedge phi0 := rfl
  rw [← this, key]
  ext v; rfl

end CoreVectorVAux2
end Existence
end EinsteinSmallDiameter
