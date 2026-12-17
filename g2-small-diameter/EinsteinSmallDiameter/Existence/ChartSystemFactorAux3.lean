import EinsteinSmallDiameter.Existence.ChartSystemFactorAux1
import EinsteinSmallDiameter.Existence.ChartSystemFactorAux2
import EinsteinSmallDiameter.Existence.ChartSystemSymbolAux1
import EinsteinSmallDiameter.Existence.ChartSystemSymbolAux2

/-!
# Aux 3 for `ChartSystemFactor.lean`: the natural factor `K₀` and its invariance under the stabiliser of `φ₀`

`facKnat ξ (F₄,F₅,Z) = ι_{ξ♯}F₄ + ξ∧((½π₇-π₁₄)∗₀F₅) - ½ ξ∧ι_{Z♯}φ₀` (the symbol of the formula
`𝒦_𝖳 = d*F₄ - d((½π₇-π₁₄)∗F₅) + ½𝔤Z`, in the sign convention of `dTFactor`: its matrix in the bridge
coordinates is the table `dTFactor`, checked exactly against `DTFactorData.lean`). `fac_Knat_equiv`: invariance under `C^*φ₀ = φ₀`.
-/

open scoped RealInnerProductSpace ContDiff
namespace EinsteinSmallDiameter
namespace Existence
open E7 G2

/-- The covector `∑ⱼ ξⱼ eʲ` as a linear form. -/
noncomputable def facXiCov (ξ : Fin 7 → ℝ) : E7 →L[ℝ] ℝ := ∑ j, ξ j • E7.coord j

/-- The vector `∑ⱼ ξⱼ eⱼ` (`ξ♯`). -/
noncomputable def facXiVec (ξ : Fin 7 → ℝ) : E7 := ∑ j, ξ j • E7.e j

theorem fac_xiCov_apply (ξ : Fin 7 → ℝ) (v : E7) : facXiCov ξ v = ∑ j, ξ j * E7.coord j v := by
  simp [facXiCov]

theorem fac_xiVec_coord (ξ : Fin 7 → ℝ) (k : Fin 7) : E7.coord k (facXiVec ξ) = ξ k := by
  simp [facXiVec, map_sum]

theorem fac_xiCov_comp (C : E7 →L[ℝ] E7) (ξ : Fin 7 → ℝ) :
    facXiCov (fun l => ∑ j, ξ j * E7.coord j (C (E7.e l))) = (facXiCov ξ).comp C := by
  ext1 v
  rw [fac_xiCov_apply]
  simp only [ContinuousLinearMap.comp_apply, fac_xiCov_apply]
  have := congrArg (fun u => ∑ j, ξ j * E7.coord j (C u)) (E7.eq_sum_e v)
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum] at this
  rw [this]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem fac_xiVec_pull (C : E7 ≃L[ℝ] E7) (hC : ∀ v, ‖C v‖ = ‖v‖) (ξ : Fin 7 → ℝ) :
    C (facXiVec (fun l => ∑ j, ξ j * E7.coord j (C (E7.e l)))) = facXiVec ξ := by
  ext k
  rw [fac_xiVec_coord]
  have h1 : ∀ u : E7, C u = ∑ l, E7.coord l u • C (E7.e l) := by
    intro u
    conv_lhs => rw [E7.eq_sum_e u]
    simp [map_sum, map_smul]
  rw [h1 (facXiVec _)]
  simp only [map_sum, map_smul, smul_eq_mul, fac_xiVec_coord]
  have horth : ∀ j k : Fin 7, ∑ l, E7.coord j (C (E7.e l)) * E7.coord k (C (E7.e l)) = if j = k then 1 else 0 := by
    intro j k
    have := fac_orth_sum C hC (E7.coord j) (E7.coord k)
    rw [this]
    simp [E7.coord_e]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ j, ∑ l, ξ j * E7.coord j (C (E7.e l)) * E7.coord k (C (E7.e l)) = ξ j * (if j = k then 1 else 0) := by
    intro j
    rw [← horth j k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  simp only [this]
  simp

theorem fac_sum_smul_sum {V : Type*} [AddCommGroup V] [Module ℝ V] (a X : Fin 7 → ℝ) (Y : Fin 7 → V) :
    (∑ k, a k * X k) • (∑ l, a l • Y l) = ∑ k, ∑ l, (a k * a l) • (X k • Y l) := by
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [smul_smul, smul_smul]
  congr 1
  ring

theorem fac_basis_change_gen {V : Type*} [AddCommGroup V] [Module ℝ V] (B : E7 ≃L[ℝ] E7)
    (hB : ∀ v, ‖B v‖ = ‖v‖) (Ψ : E7 →ₗ[ℝ] V) (x : V →ₗ[ℝ] ℝ) :
    ∑ m, x (Ψ (B (E7.e m))) • Ψ (B (E7.e m)) = ∑ m, x (Ψ (E7.e m)) • Ψ (E7.e m) := by
  have hexp : ∀ u : E7, Ψ u = ∑ k, E7.coord k u • Ψ (E7.e k) := by
    intro u
    conv_lhs => rw [E7.eq_sum_e u]
    simp [map_sum, map_smul]
  have horth : ∀ k l : Fin 7, ∑ m, E7.coord k (B (E7.e m)) * E7.coord l (B (E7.e m)) = if k = l then 1 else 0 := by
    intro k l
    rw [fac_orth_sum B hB (E7.coord k) (E7.coord l)]
    simp [E7.coord_e]
  have h1 : ∀ m, x (Ψ (B (E7.e m))) • Ψ (B (E7.e m)) =
      ∑ k, ∑ l, (E7.coord k (B (E7.e m)) * E7.coord l (B (E7.e m))) • (x (Ψ (E7.e k)) • Ψ (E7.e l)) := by
    intro m
    have hx : x (Ψ (B (E7.e m))) = ∑ k, E7.coord k (B (E7.e m)) * x (Ψ (E7.e k)) := by
      conv_lhs => rw [hexp (B (E7.e m))]
      simp [map_sum, map_smul]
    rw [hx]
    conv_lhs => rw [hexp (B (E7.e m))]
    exact fac_sum_smul_sum _ _ _
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, horth]
  simp

/-- `ι_v φ₀` as a 2-form. -/
noncomputable def facIota (v : E7) : Alt 2 := ContinuousAlternatingMap.curryLeft stdPhi v

noncomputable def facIotaL : E7 →ₗ[ℝ] Alt 2 :=
  ((ContinuousAlternatingMap.curryLeft stdPhi : E7 →L[ℝ] Alt 2) : E7 →ₗ[ℝ] Alt 2)

theorem facIotaL_apply (v : E7) : facIotaL v = facIota v := rfl

/-- The linear form `β ↦ ⟨γ, β⟩/3` on 2-forms. -/
noncomputable def facXL (γ : Alt 2) : Alt 2 →ₗ[ℝ] ℝ where
  toFun β := altInner2 γ β / 3
  map_add' a b := by
    rw [csym_altInner2_comm γ (a + b), csym_altInner2_add_left, csym_altInner2_comm a γ,
      csym_altInner2_comm b γ]
    ring
  map_smul' r a := by
    rw [csym_altInner2_comm γ (r • a), csym_altInner2_smul_left, csym_altInner2_comm a γ]
    simp only [RingHom.id_apply, smul_eq_mul]
    ring

/-- `π₇` of a 2-form: `∑ₘ ⟨β, ι_{eₘ}φ₀⟩/3 · ι_{eₘ}φ₀`. -/
noncomputable def facPi7 (β : Alt 2) : Alt 2 := ∑ m, (altInner2 β (facIota (E7.e m)) / 3) • facIota (E7.e m)

theorem fac_pi7_pull (C : E7 ≃L[ℝ] E7) (hC : pullAlt (C : E7 →L[ℝ] E7) stdPhi = stdPhi) (β : Alt 2) :
    pullAlt (C : E7 →L[ℝ] E7) (facPi7 β) = facPi7 (pullAlt (C : E7 →L[ℝ] E7) β) := by
  have hC0 : pullAlt (C : E7 →L[ℝ] E7) phi0 = phi0 := by rwa [stdPhi_eq_phi0] at hC
  have hI := norm_apply_of_pullAlt_phi0 C hC0
  have hIs : ∀ v, ‖C.symm v‖ = ‖v‖ := by
    intro v
    have := hI (C.symm v)
    simpa using this.symm
  have hι : ∀ w, pullAlt (C : E7 →L[ℝ] E7) (facIota w) = facIota (C.symm w) := by
    intro w
    have := csn_curryLeft_pullAlt (C : E7 →L[ℝ] E7) stdPhi (C.symm w)
    rw [hC] at this
    simpa [facIota] using this.symm
  set γ := pullAlt (C : E7 →L[ℝ] E7) β with hγ
  have e1 : ∀ m, altInner2 β (facIota (E7.e m)) = altInner2 γ (facIota (C.symm (E7.e m))) := by
    intro m
    rw [← hι, hγ, csn_altInner2_pullAlt C hI]
  have hlin : pullAlt (C : E7 →L[ℝ] E7) (facPi7 β) =
      ∑ m, (altInner2 β (facIota (E7.e m)) / 3) • facIota (C.symm (E7.e m)) := by
    unfold facPi7
    rw [show pullAlt (C : E7 →L[ℝ] E7) (∑ m, (altInner2 β (facIota (E7.e m)) / 3) • facIota (E7.e m)) =
      csymCompCLM (C : E7 →L[ℝ] E7) (∑ m, (altInner2 β (facIota (E7.e m)) / 3) • facIota (E7.e m)) from rfl]
    simp only [map_sum, map_smul, csymCompCLM_apply, hι]
  rw [hlin]
  simp only [e1]
  have := fac_basis_change_gen C.symm hIs facIotaL (facXL γ)
  simpa [facIotaL_apply, facXL, facPi7] using this

/-- `ξ ∧ β` for a covector `ξ = ∑ⱼ ξⱼ eʲ` and a 2-form `β` (the symbol of `d`). -/
noncomputable def facWd (ξ : Fin 7 → ℝ) (β : Alt 2) : Alt 3 :=
  ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E7 ℝ ((facXiCov ξ).smulRight β)

/-- `½π₇ - π₁₄ = (3/2)π₇ - 1` on 2-forms. -/
noncomputable def facPi (β : Alt 2) : Alt 2 := (3 / 2 : ℝ) • facPi7 β - β

/-- The vector `Z♯` of a 1-form. -/
noncomputable def facZvec (Z : Alt 1) : E7 := ∑ i, Z (fun _ => E7.e i) • E7.e i

/-- The natural left factor at `φ₀` (symbol of `𝒦_𝖳(F₄,F₅,Z) = d*F₄ - d((½π₇ - π₁₄)∗F₅) + ½𝔤Z` in the
sign convention of `dTFactor`): `K₀(ξ)(F₄,F₅,Z) = ι_{ξ♯}F₄ + ξ∧((½π₇-π₁₄)∗F₅) - ½ ξ∧ι_{Z♯}φ₀`. -/
noncomputable def facKnat (ξ : Fin 7 → ℝ) (t : Alt 4 × Alt 5 × Alt 1) : Alt 3 :=
  t.1.curryLeft (facXiVec ξ) +
    facWd ξ (facPi (o7.formHodgeStar five_add_two t.2.1)) -
      (1 / 2 : ℝ) • facWd ξ (facIota (facZvec t.2.2))

theorem fac_wd_pull (A : E7 →L[ℝ] E7) (ξ : Fin 7 → ℝ) (β : Alt 2) :
    pullAlt A (facWd ξ β) = facWd (fun l => ∑ j, ξ j * E7.coord j (A (E7.e l))) (pullAlt A β) := by
  unfold facWd
  rw [fac_xiCov_comp, ← fac_alt_pull]
  congr 1

theorem fac_Z_lin (Z : Alt 1) (v : E7) : Z (fun _ => v) = ∑ l, E7.coord l v * Z (fun _ => E7.e l) := by
  have hupd : ∀ a b : E7, Function.update (fun _ : Fin 1 => a) 0 b = fun _ => b := by
    intro a b; ext i; fin_cases i; simp
  have hadd : ∀ a b : E7, Z (fun _ => a + b) = Z (fun _ => a) + Z (fun _ => b) := by
    intro a b
    have h2 := Z.map_update_add (fun _ : Fin 1 => a) 0 a b
    simpa [hupd] using h2
  have hsm : ∀ (c : ℝ) (a : E7), Z (fun _ => c • a) = c * Z (fun _ => a) := by
    intro c a
    have h2 := Z.map_update_smul (fun _ : Fin 1 => a) 0 c a
    simpa [hupd] using h2
  let L : E7 →ₗ[ℝ] ℝ :=
    { toFun := fun a => Z (fun _ => a)
      map_add' := hadd
      map_smul' := fun c a => by simpa using hsm c a }
  have := congrArg L (E7.eq_sum_e v)
  simp only [map_sum, map_smul, smul_eq_mul] at this
  exact this

theorem fac_zvec_pull (C : E7 ≃L[ℝ] E7) (hC : ∀ v, ‖C v‖ = ‖v‖) (Z : Alt 1) :
    C (facZvec (pullAlt (C : E7 →L[ℝ] E7) Z)) = facZvec Z := by
  ext k
  have h1 : ∀ u : E7, C u = ∑ l, E7.coord l u • C (E7.e l) := by
    intro u
    conv_lhs => rw [E7.eq_sum_e u]
    simp [map_sum, map_smul]
  rw [facZvec, h1]
  simp only [map_sum, map_smul, smul_eq_mul, facZvec, pullAlt_apply]
  have horth : ∀ j k : Fin 7, ∑ l, E7.coord j (C (E7.e l)) * E7.coord k (C (E7.e l)) = if j = k then 1 else 0 := by
    intro j k
    rw [fac_orth_sum C hC (E7.coord j) (E7.coord k)]
    simp [E7.coord_e]
  simp only [E7.coord_e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hZ : ∀ x, Z (fun _ => (C : E7 →L[ℝ] E7) (E7.e x)) = ∑ l, E7.coord l (C (E7.e x)) * Z (fun _ => E7.e l) :=
    fun x => fac_Z_lin Z _
  simp only [hZ]
  have : ∀ x, (∑ l, E7.coord l (C (E7.e x)) * Z (fun _ => E7.e l)) * E7.coord k (C (E7.e x)) =
      ∑ l, Z (fun _ => E7.e l) * (E7.coord l (C (E7.e x)) * E7.coord k (C (E7.e x))) := by
    intro x
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  simp only [this]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, horth]
  simp

/-- **Abstract invariance of the natural factor** under the stabiliser of `φ₀`: `C^*(K₀(ξ)t) = K₀(ξ∘C)(C^*t)`.
Proof: `ι`, `∧`, `∗₀` (`csym_stab_star`), `π₇` (`fac_pi7_pull`: orthonormal-basis independence) and `ι_{·}φ₀`
are natural. -/
theorem fac_Knat_equiv (C : E7 ≃L[ℝ] E7) (hC : pullAlt (C : E7 →L[ℝ] E7) stdPhi = stdPhi)
    (ξ : Fin 7 → ℝ) (t : Alt 4 × Alt 5 × Alt 1) :
    pullAlt (C : E7 →L[ℝ] E7) (facKnat ξ t) =
      facKnat (fun l => ∑ j, ξ j * E7.coord j (C (E7.e l)))
        (pullAlt (C : E7 →L[ℝ] E7) t.1, pullAlt (C : E7 →L[ℝ] E7) t.2.1, pullAlt (C : E7 →L[ℝ] E7) t.2.2) := by
  have hC0 : pullAlt (C : E7 →L[ℝ] E7) phi0 = phi0 := by rwa [stdPhi_eq_phi0] at hC
  have hI := norm_apply_of_pullAlt_phi0 C hC0
  have hι : ∀ w, pullAlt (C : E7 →L[ℝ] E7) (facIota w) = facIota (C.symm w) := by
    intro w
    have := csn_curryLeft_pullAlt (C : E7 →L[ℝ] E7) stdPhi (C.symm w)
    rw [hC] at this
    simpa [facIota] using this.symm
  have hPi : ∀ β : Alt 2, pullAlt (C : E7 →L[ℝ] E7) (facPi β) = facPi (pullAlt (C : E7 →L[ℝ] E7) β) := by
    intro β
    unfold facPi
    show csymCompCLM (C : E7 →L[ℝ] E7) _ = _
    rw [map_sub, map_smul]
    simp only [csymCompCLM_apply]
    rw [fac_pi7_pull C hC β]
  unfold facKnat
  show csymCompCLM (C : E7 →L[ℝ] E7) _ = _
  rw [map_sub, map_add, map_smul]
  simp only [csymCompCLM_apply]
  have t1 : pullAlt (C : E7 →L[ℝ] E7) (t.1.curryLeft (facXiVec ξ)) =
      (pullAlt (C : E7 →L[ℝ] E7) t.1).curryLeft
        (facXiVec (fun l => ∑ j, ξ j * E7.coord j (C (E7.e l)))) := by
    rw [csn_curryLeft_pullAlt]
    erw [fac_xiVec_pull C hI ξ]
  have t2 : pullAlt (C : E7 →L[ℝ] E7) (facWd ξ (facPi (o7.formHodgeStar five_add_two t.2.1))) =
      facWd (fun l => ∑ j, ξ j * E7.coord j (C (E7.e l)))
        (facPi (o7.formHodgeStar five_add_two (pullAlt (C : E7 →L[ℝ] E7) t.2.1))) := by
    rw [fac_wd_pull, hPi, csym_stab_star C hC0]
    rfl
  have t3 : pullAlt (C : E7 →L[ℝ] E7) (facWd ξ (facIota (facZvec t.2.2))) =
      facWd (fun l => ∑ j, ξ j * E7.coord j (C (E7.e l)))
        (facIota (facZvec (pullAlt (C : E7 →L[ℝ] E7) t.2.2))) := by
    rw [fac_wd_pull, hι]
    congr 2
    have := congrArg C.symm (fac_zvec_pull C hI t.2.2)
    simpa using this.symm
  rw [t1, t2, t3]

end Existence
end EinsteinSmallDiameter
