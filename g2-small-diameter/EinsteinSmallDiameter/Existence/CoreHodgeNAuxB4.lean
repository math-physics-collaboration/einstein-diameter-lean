import EinsteinSmallDiameter.Existence.CoreHodgeNAuxB1
import EinsteinSmallDiameter.Existence.CoreHodgeNAuxB3
import EinsteinSmallDiameter.Existence.CoreHodgeNAuxA3
import EinsteinSmallDiameter.Existence.CoreCodiffAux1

open scoped ContDiff Manifold Topology InnerProductSpace
open Set Bundle

/-!
# Helpers for `CoreHodgeN.lean`, second group, part 4

The `g_p`-orthonormal basis `U = (X₀,X₁,X₂,ιF₀..ιF₃)` of `T_pN`, the star `starφ (phiN Y p)` as a sum
over increasing tuples with the determinant `Ub.det`, and the same formula for `∗_Y` in the basis `F`.
-/

namespace EinsteinSmallDiameter
namespace Existence
namespace CoreHodgeNAuxB
open Construction CoreProduct CoreFrame

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (Y : CoreY)

/-- The `g_p`-orthonormal basis `(X₀,X₁,X₂, ιF₀,…,ιF₃)` of `T_pN`. -/
noncomputable def Ucon (p : E3 × Y.ah.Y) (c : Fin 7) : E7 :=
  if h : (c : ℕ) < 3 then Xv ⟨c, h⟩ else
    incYL (adaptedBasis Y p.2 ⟨c - 3, by have := c.2; omega⟩)

theorem coords_Ucon (p : E3 × Y.ah.Y) (c d : Fin 7) :
    adaptedCoords Y p c (Ucon Y p d) = if c = d then 1 else 0 := by
  unfold Ucon
  by_cases hd : (d : ℕ) < 3
  · rw [dif_pos hd, CoreHodgeNAuxA3.chna_adaptedCoords_Xv]
    simp [Fin.ext_iff]
  · rw [dif_neg hd, adaptedCoords_incYL]
    by_cases h1 : (c : ℕ) < 3
    · rw [dif_pos h1, if_neg (by intro h; subst h; exact hd h1)]
    · rw [dif_neg h1]
      have := orthonormal_iff_ite.mp (adaptedBasis Y p.2).orthonormal
        (⟨c - 3, by have := c.2; omega⟩ : Fin 4) ⟨d - 3, by have := d.2; omega⟩
      rw [this]
      by_cases h3 : c = d
      · subst h3; simp
      · rw [if_neg h3, if_neg]
        intro h
        apply h3
        simp only [Fin.mk.injEq] at h
        ext; omega

theorem inner_adaptedMap (p : E3 × Y.ah.Y) (u v : E7) :
    ⟪adaptedMap Y p u, adaptedMap Y p v⟫_ℝ = ∑ c, adaptedCoords Y p c u * adaptedCoords Y p c v := by
  rw [E7.inner_eq]
  simp only [adaptedMap_apply, adaptedFun, E7.coord_ofFun, Fin.sum_univ_seven]
  simp [signN, permN]
  ring

theorem orthonormal_b (p : E3 × Y.ah.Y) :
    Orthonormal ℝ (fun c : Fin 7 => adaptedMap Y p (Ucon Y p c)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_adaptedMap]
  simp only [coords_Ucon]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

/-- The orthonormal basis `b_c = Ξ U_c` of `E7` (standard inner product). -/
noncomputable def bONB (p : E3 × Y.ah.Y) : OrthonormalBasis (Fin 7) ℝ E7 :=
  (basisOfOrthonormalOfCardEqFinrank (orthonormal_b Y p)
    (by simp [G2.finrank_E7.out])).toOrthonormalBasis
    (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact orthonormal_b Y p)

theorem bONB_apply (p : E3 × Y.ah.Y) (c : Fin 7) : bONB Y p c = adaptedMap Y p (Ucon Y p c) := by
  simp [bONB, Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]

/-- The basis `U_c` of `E7`. -/
noncomputable def Ub (p : E3 × Y.ah.Y) : Module.Basis (Fin 7) ℝ E7 :=
  (bONB Y p).toBasis.map (adaptedMap Y p).symm.toLinearEquiv

theorem Ub_apply (p : E3 × Y.ah.Y) (c : Fin 7) : Ub Y p c = Ucon Y p c := by
  simp [Ub, bONB_apply]

theorem bONB_eq_sgn (p : E3 × Y.ah.Y) (c : Fin 7) :
    bONB Y p c = (![1, 1, -1, 1, -1, 1, -1] : Fin 7 → ℝ) c • E7.e ((![0, 1, 6, 2, 4, 3, 5] : Fin 7 → Fin 7) c) := by
  rw [bONB_apply]
  apply E7.ext
  intro j
  rw [adaptedMap_apply]
  simp only [adaptedFun, E7.coord_ofFun, coords_Ucon, map_smul, E7.coord_e, smul_eq_mul]
  fin_cases c <;> fin_cases j <;> simp [signN, permN]

theorem vol_bONB (p : E3 × Y.ah.Y) : G2.o7.volumeForm (fun c => bONB Y p c) = -1 := by
  have h1 : (fun c => bONB Y p c) = fun c => (![1, 1, -1, 1, -1, 1, -1] : Fin 7 → ℝ) c •
      E7.e ((![0, 1, 6, 2, 4, 3, 5] : Fin 7 → Fin 7) c) := funext fun c => bONB_eq_sgn Y p c
  rw [h1, AlternatingMap.map_smul_univ, G2.vol_e_comp]
  have hs : G2.sgnProd (List.ofFn fun i => (((![0, 1, 6, 2, 4, 3, 5] : Fin 7 → Fin 7) i : Fin 7) : ℕ)) = -1 := by
    decide
  rw [hs]
  simp [Fin.prod_univ_seven]

theorem vol_Xi (p : E3 × Y.ah.Y) (v : Fin 7 → E7) :
    G2.o7.volumeForm (fun i => adaptedMap Y p (v i)) = -((Ub Y p).det v) := by
  have h := AlternatingMap.eq_smul_basis_det (Ub Y p)
    (G2.o7.volumeForm.compLinearMap ((adaptedMap Y p : E7 →L[ℝ] E7) : E7 →ₗ[ℝ] E7))
  have h2 := congrArg (fun f => f v) h
  simp only [AlternatingMap.compLinearMap_apply, AlternatingMap.smul_apply, smul_eq_mul] at h2
  have h3 : (fun i => ((adaptedMap Y p : E7 →L[ℝ] E7) : E7 →ₗ[ℝ] E7) (Ub Y p i)) =
      fun c => bONB Y p c := by
    funext c; rw [Ub_apply, bONB_apply]; rfl
  rw [h3, vol_bONB] at h2
  simpa using h2

theorem starφ_eval (p : E3 × Y.ah.Y) {k l : ℕ} (hkl : k + l = Module.finrank ℝ E7) (ζ : Alt k)
    (w : Fin l → E7) :
    starφ (phiN Y p) hkl ζ w = -∑ s : Set.powersetCard (Fin 7) k,
      ζ (Ucon Y p ∘ Set.powersetCard.ofFinEmbEquiv.symm s) *
        (Ub Y p).det (Fin.append (Ucon Y p ∘ Set.powersetCard.ofFinEmbEquiv.symm s) w ∘
          Fin.cast (hkl.trans G2.finrank_E7.out).symm) := by
  rw [starφ_phiN]
  show (G2.o7.formHodgeStar hkl _) _ = _
  rw [CoreCodiffAux.formHodgeStar_apply_orthonormal G2.o7 hkl (bONB Y p)]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have e1 : (fun i => (adaptedMap Y p : E7 →L[ℝ] E7) (w i)) = (fun i => adaptedMap Y p (w i)) := rfl
  have hA : (pullAlt (((adaptedMap Y p).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) ζ)
      (bONB Y p ∘ Set.powersetCard.ofFinEmbEquiv.symm s) =
      ζ (Ucon Y p ∘ Set.powersetCard.ofFinEmbEquiv.symm s) := by
    rw [pullAlt_apply]
    congr 1
    funext i
    simp [bONB_apply]
  rw [hA]
  have e2 : G2.o7.volumeForm ((Fin.append (bONB Y p ∘ Set.powersetCard.ofFinEmbEquiv.symm s)
      (fun i => (adaptedMap Y p : E7 →L[ℝ] E7) (w i))) ∘ Fin.cast (hkl.trans G2.finrank_E7.out).symm) =
      G2.o7.volumeForm (fun i => adaptedMap Y p ((Fin.append (Ucon Y p ∘ Set.powersetCard.ofFinEmbEquiv.symm s) w ∘
        Fin.cast (hkl.trans G2.finrank_E7.out).symm) i)) := by
    congr 1
    funext i
    simp only [Function.comp_apply]
    refine Fin.addCases (fun a => ?_) (fun a => ?_) (Fin.cast (hkl.trans G2.finrank_E7.out).symm i)
    · simp [Fin.append_left, bONB_apply]
    · simp [Fin.append_right]
  rw [vol_Xi] at e2
  refine Eq.trans (congrArg (fun t => ζ (Ucon Y p ∘ Set.powersetCard.ofFinEmbEquiv.symm s) * t) e2) ?_
  ring


/-- `vol_Y(F₀,…,F₃) = -1` for the adapted basis (`W₀ ∧ W₀ = 2 vol_Y`, `W₀ = f⁰¹ - f²³`). -/
theorem vol_Y_adapted (y : Y.ah.Y) :
    TauCeti.riemannianVolumeForm Y.ah.orientation y (fun k : Fin 4 => adaptedBasis Y y k) = -1 := by
  set F := adaptedBasis Y y with hF
  set s := TauCeti.riemannianVolumeForm Y.ah.orientation y (fun k : Fin 4 => F k) with hs
  have e := TauCeti.SmoothForm.wedge_apply (Y.ah.W 0) (Y.ah.W 0) y (fun k : Fin (2 + 2) => F k)
  rw [Y.ah.W_wedge 0 0 y] at e
  have c1 : ∀ σ : Equiv.Perm (Fin (2 + 2)),
      (fun k : Fin 2 => F (σ (Fin.castAdd 2 k))) = ![F (σ 0), F (σ 1)] := by
    intro σ; funext k; fin_cases k <;> rfl
  have c2 : ∀ σ : Equiv.Perm (Fin (2 + 2)),
      (fun k : Fin 2 => F (σ (Fin.natAdd 2 k))) = ![F (σ 2), F (σ 3)] := by
    intro σ; funext k; fin_cases k <;> rfl
  simp only [c1, c2, Units.smul_def] at e
  rw [wedge22_sum ((Y.ah.W 0).val y) ((Y.ah.W 0).val y) (fun k => F k)] at e
  have hsv : TauCeti.riemannianVolumeForm Y.ah.orientation y (fun k => F k) = s := rfl
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, Nat.factorial, hsv] at e
  norm_num at e
  have hon := orthonormal_iff_ite.mp F.orthonormal
  have spec := (adaptedBasis_spec Y y)
  have w01 := (spec (F 0) (F 1)).1
  have w23 := (spec (F 2) (F 3)).1
  have w02 := (spec (F 0) (F 2)).1
  have w13 := (spec (F 1) (F 3)).1
  have w03 := (spec (F 0) (F 3)).1
  have w12 := (spec (F 1) (F 2)).1
  simp only [← hF, hon] at w01 w23 w02 w13 w03 w12
  norm_num at w01 w23 w02 w13 w03 w12
  rw [w01, w23, w02, w13, w03, w12] at e
  linarith

theorem hodgeStar_Y_eval {q l : ℕ} (hY : q + l = 4) (β : TauCeti.RoughForm 𝓘₄ Y.ah.Y ℝ q) (y : Y.ah.Y)
    (u : Fin l → TangentSpace 𝓘₄ y) :
    TauCeti.RoughForm.hodgeStar Y.ah.orientation hY β y u =
      -∑ t : Set.powersetCard (Fin 4) q,
        β y (adaptedBasis Y y ∘ Set.powersetCard.ofFinEmbEquiv.symm t) *
          (adaptedBasis Y y).toBasis.det
            (Fin.append (adaptedBasis Y y ∘ Set.powersetCard.ofFinEmbEquiv.symm t) u ∘
              Fin.cast hY.symm) := by
  rw [TauCeti.RoughForm.hodgeStar_apply]
  letI := Y.ah.orientation.fact_finrank_tangentSpace y
  rw [CoreCodiffAux.formHodgeStar_apply_orthonormal _ _ (adaptedBasis Y y)]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hv : ∀ v : Fin 4 → TangentSpace 𝓘₄ y,
      ((TauCeti.Manifold.Orientation.orientationAt Y.ah.orientation y).volumeForm) v =
        -((adaptedBasis Y y).toBasis.det v) := by
    intro v
    have h := AlternatingMap.eq_smul_basis_det (adaptedBasis Y y).toBasis
      ((TauCeti.Manifold.Orientation.orientationAt Y.ah.orientation y).volumeForm)
    have h2 := congrArg (fun f => f v) h
    simp only [AlternatingMap.smul_apply, smul_eq_mul] at h2
    have h3 : ((TauCeti.Manifold.Orientation.orientationAt Y.ah.orientation y).volumeForm)
        (fun i => (adaptedBasis Y y).toBasis i) = -1 := by
      rw [← TauCeti.riemannianVolumeForm_apply]
      exact vol_Y_adapted Y y
    rw [h3] at h2
    simpa using h2
  rw [hv]
  ring

end CoreHodgeNAuxB
end Existence
end EinsteinSmallDiameter
