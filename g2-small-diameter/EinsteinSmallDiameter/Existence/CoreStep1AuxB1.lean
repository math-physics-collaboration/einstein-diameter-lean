import EinsteinSmallDiameter.Existence.CoreStep1Aux4
import EinsteinSmallDiameter.Existence.CoreProduct

/-!
# Pointwise algebra of `∗_N` on 1-forms in the adapted frame (helper of `CoreStep1.lean`)

Lemma `codiff1_d_eq_neg_prodLaplacian`, stage 1. With `Ef p = (X₀,X₁,X₂,ιF₀,…,ιF₃)` the adapted frame
(`Ξ_p Ef = (e₀, e₁, −e₆, e₂, −e₄, e₃, −e₅)`) and `vol_N = Ξ^*vol₀`:
`∗_N α = ∑ₘ α(Eₘ) ι_{Eₘ} vol_N` (`starφ_one_frame`), `vol_N(Ef) = −1` (`volN_comp`), and the
evaluations `starV_*` of `∗_Nα` on frame tuples.
-/

open scoped ContDiff Manifold Topology InnerProductSpace
open Set Bundle
namespace EinsteinSmallDiameter
namespace Existence
namespace CoreStep1AuxB
open Construction CoreProduct CoreFrame G2
local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)
/-- the volume form of `g_Ξ`: `Ξ^* vol₀` -/
noncomputable def volΞ (Ξ : E7 ≃L[ℝ] E7) : Alt 7 :=
  pullAlt (Ξ : E7 →L[ℝ] E7) (AlternatingMap.toContinuousAlternatingMap o7.volumeForm)

theorem volΞ_apply (Ξ : E7 ≃L[ℝ] E7) (v : Fin 7 → E7) :
    volΞ Ξ v = o7.volumeForm (fun i => Ξ (v i)) := by
  unfold volΞ; rw [pullAlt_apply]; rfl

theorem star_one_expand (Ξ : E7 ≃L[ℝ] E7) (α : Alt 1) (w : Fin 6 → E7) :
    pullAlt (Ξ : E7 →L[ℝ] E7) (o7.formHodgeStar (show 1 + 6 = Module.finrank ℝ E7 from
      (by rw [G2.finrank_E7.out]))
      (pullAlt ((Ξ.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) α)) w =
    ∑ j : Fin 7, α ![Ξ.symm (E7.e j)] * volΞ Ξ (Fin.cons (Ξ.symm (E7.e j)) w) := by
  rw [pullAlt_apply]
  rw [G2.formHodgeStar_expand (k := 1) (l := 6) (by norm_num)]
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 7)) _ _ (fun a => ?_)
  have h1 : ecoef (pullAlt ((Ξ.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) α) a =
      α ![Ξ.symm (E7.e (a 0))] := by
    simp only [ecoef, pullAlt_apply, ContinuousLinearEquiv.coe_coe]
    have : (fun i : Fin 1 => Ξ.symm (E7.e (a i))) = ![Ξ.symm (E7.e (a 0))] := by
      funext i; fin_cases i; rfl
    rw [this]
  have h2 : (Fin.append (fun i => E7.e (a i)) (fun i => Ξ (w i)) ∘ Fin.cast (by norm_num : 7 = 1 + 6)) =
      (fun i => Ξ ((Fin.cons (Ξ.symm (E7.e (a 0))) w : Fin 7 → E7) i)) := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · have h0 : (Fin.cast (by norm_num : 7 = 1 + 6) (0 : Fin 7)) = Fin.castAdd 6 (0 : Fin 1) :=
        Fin.ext (by simp)
      simp only [Function.comp_apply, h0, Fin.append_left, Fin.cons_zero, ContinuousLinearEquiv.apply_symm_apply]
    · have h0 : (Fin.cast (by norm_num : 7 = 1 + 6) (i.succ : Fin 7)) = Fin.natAdd 1 i :=
        Fin.ext (by simp [add_comm])
      simp only [Function.comp_apply, h0, Fin.append_right, Fin.cons_succ]
  simp only [Equiv.funUnique_apply]
  rw [h1, volΞ_apply]
  exact congrArg (fun t => α ![Ξ.symm (E7.e (a 0))] * o7.volumeForm t) h2

variable (Y : CoreY)

/-- the adapted frame vector `F_c ∈ E4`. -/
noncomputable def Fv (y : Y.ah.Y) (c : Fin 4) : E4 := (adaptedBasis Y y c : TangentSpace 𝓘₄ y)

theorem adaptedCoords_Xv (p : E3 × Y.ah.Y) (j : Fin 7) (i : Fin 3) :
    adaptedCoords Y p j (Xv i) = if (j : ℕ) = i then 1 else 0 := by
  unfold adaptedCoords Xv
  rw [e37.symm_apply_apply]
  by_cases h : (j : ℕ) < 3
  · simp only [h, dite_true, PiLp.single_apply]
    simp [Fin.ext_iff]
  · have : (j : ℕ) ≠ i := by have := i.2; omega
    simp only [h, dite_false, this, ite_false]
    exact inner_zero_right _

theorem adaptedCoords_incYL (p : E3 × Y.ah.Y) (j : Fin 7) (c : Fin 4) :
    adaptedCoords Y p j (incYL (Fv Y p.2 c)) = if (j : ℕ) = c + 3 then 1 else 0 := by
  unfold adaptedCoords
  have h0 : e37.symm (incYL (Fv Y p.2 c)) = (0, Fv Y p.2 c) := by
    simp [incYL]
  rw [h0]
  by_cases h : (j : ℕ) < 3
  · have : (j : ℕ) ≠ c + 3 := by omega
    simp [h, this]
  · have hb := orthonormal_iff_ite.1 (adaptedBasis Y p.2).orthonormal (⟨j - 3, by have := j.2; omega⟩ : Fin 4) c
    simp only [h, dite_false]
    change ⟪adaptedBasis Y p.2 _, (adaptedBasis Y p.2 c : TangentSpace 𝓘₄ p.2)⟫_ℝ = _
    rw [hb]
    simp only [Fin.ext_iff]
    by_cases hc : (j : ℕ) = c + 3
    · simp [hc]
    · have : ¬ ((j : ℕ) - 3 = c) := by omega
      simp [hc, this]

/-- general: `Ξ_p u` coordinates. -/
theorem adaptedMap_coord (p : E3 × Y.ah.Y) (u : E7) (j : Fin 7) :
    E7.coord j (adaptedMap Y p u) = signN j * adaptedCoords Y p (permN j) u := by
  rw [adaptedMap_apply]; simp [adaptedFun]

theorem Xi_X0 (p : E3 × Y.ah.Y) : adaptedMap Y p (Xv 0) = E7.e 0 := by
  ext j
  have := adaptedMap_coord Y p (Xv 0) j
  change E7.coord j _ = E7.coord j _
  rw [this]
  fin_cases j <;> simp [signN, permN, adaptedCoords_Xv]

theorem Xi_X1 (p : E3 × Y.ah.Y) : adaptedMap Y p (Xv 1) = E7.e 1 := by
  ext j
  have := adaptedMap_coord Y p (Xv 1) j
  change E7.coord j _ = E7.coord j _
  rw [this]
  fin_cases j <;> simp [signN, permN, adaptedCoords_Xv]

theorem Xi_X2 (p : E3 × Y.ah.Y) : adaptedMap Y p (Xv 2) = -E7.e 6 := by
  ext j
  have := adaptedMap_coord Y p (Xv 2) j
  change E7.coord j _ = E7.coord j _
  rw [this]
  fin_cases j <;> simp [signN, permN, adaptedCoords_Xv]

theorem Xi_F0 (p : E3 × Y.ah.Y) : adaptedMap Y p (incYL (Fv Y p.2 0)) = E7.e 2 := by
  ext j
  have := adaptedMap_coord Y p (incYL (Fv Y p.2 0)) j
  change E7.coord j _ = E7.coord j _
  rw [this]
  fin_cases j <;> simp [signN, permN, adaptedCoords_incYL]

theorem Xi_F1 (p : E3 × Y.ah.Y) : adaptedMap Y p (incYL (Fv Y p.2 1)) = -E7.e 4 := by
  ext j
  have := adaptedMap_coord Y p (incYL (Fv Y p.2 1)) j
  change E7.coord j _ = E7.coord j _
  rw [this]
  fin_cases j <;> simp [signN, permN, adaptedCoords_incYL]

theorem Xi_F2 (p : E3 × Y.ah.Y) : adaptedMap Y p (incYL (Fv Y p.2 2)) = E7.e 3 := by
  ext j
  have := adaptedMap_coord Y p (incYL (Fv Y p.2 2)) j
  change E7.coord j _ = E7.coord j _
  rw [this]
  fin_cases j <;> simp [signN, permN, adaptedCoords_incYL]

theorem Xi_F3 (p : E3 × Y.ah.Y) : adaptedMap Y p (incYL (Fv Y p.2 3)) = -E7.e 5 := by
  ext j
  have := adaptedMap_coord Y p (incYL (Fv Y p.2 3)) j
  change E7.coord j _ = E7.coord j _
  rw [this]
  fin_cases j <;> simp [signN, permN, adaptedCoords_incYL]


/-- the adapted frame `(X₀,X₁,X₂,ιF₀,…,ιF₃)` -/
noncomputable def Ef (p : E3 × Y.ah.Y) : Fin 7 → E7 :=
  ![Xv 0, Xv 1, Xv 2, incYL (Fv Y p.2 0), incYL (Fv Y p.2 1), incYL (Fv Y p.2 2), incYL (Fv Y p.2 3)]

/-- `vol_N` at `p`. -/
noncomputable def volN (p : E3 × Y.ah.Y) : Alt 7 := volΞ (adaptedMap Y p)

theorem alt_cons_smul {k : ℕ} (κ : Alt (k + 1)) (c : ℝ) (v : E7) (w : Fin k → E7) :
    κ (Fin.cons (c • v) w) = c * κ (Fin.cons v w) := by
  have := κ.toMultilinearMap.cons_smul w c v
  simpa using this

theorem alt1_smul (α : Alt 1) (c : ℝ) (v : E7) : α ![c • v] = c * α ![v] :=
  alt_cons_smul α c v ![]

theorem symm_eq_of (Ξ : E7 ≃L[ℝ] E7) {u v : E7} (h : Ξ u = v) : Ξ.symm v = u :=
  (ContinuousLinearEquiv.symm_apply_eq _).2 h.symm

theorem starφ_one_frame (p : E3 × Y.ah.Y) (α : Alt 1) (w : Fin 6 → E7) :
    starφ (phiN Y p) one_add_six α w =
      ∑ m : Fin 7, α ![Ef Y p m] * volN Y p (Fin.cons (Ef Y p m) w) := by
  rw [starφ_phiN Y p one_add_six, star_one_expand]
  have n1 : ∀ v : E7, -v = (-1 : ℝ) • v := fun v => by simp
  have s0 := symm_eq_of _ (Xi_X0 Y p)
  have s1 := symm_eq_of _ (Xi_X1 Y p)
  have s2 := symm_eq_of _ (Xi_F0 Y p)
  have s3 := symm_eq_of _ (Xi_F2 Y p)
  have s4 : (adaptedMap Y p).symm (E7.e 4) = (-1 : ℝ) • incYL (Fv Y p.2 1) :=
    symm_eq_of _ (by rw [map_smul, Xi_F1]; simp)
  have s5 : (adaptedMap Y p).symm (E7.e 5) = (-1 : ℝ) • incYL (Fv Y p.2 3) :=
    symm_eq_of _ (by rw [map_smul, Xi_F3]; simp)
  have s6 : (adaptedMap Y p).symm (E7.e 6) = (-1 : ℝ) • Xv 2 :=
    symm_eq_of _ (by rw [map_smul, Xi_X2]; simp)
  simp only [Fin.sum_univ_seven, volN, Ef, s0, s1, s2, s3, s4, s5, s6, alt1_smul, alt_cons_smul]
  simp
  ring

theorem vol0_perm (σ : Equiv.Perm (Fin 7)) :
    o7.volumeForm (fun i => E7.e (σ i)) = -(Equiv.Perm.sign σ : ℤ) := by
  have := o7.volumeForm.map_perm (fun i => E7.e i) σ
  have h7 : o7.volumeForm (fun i => E7.e i) = -1 := by
    have := vol_o7_e
    convert this using 2
    funext i; fin_cases i <;> rfl
  rw [show (fun i => E7.e (σ i)) = (fun i => E7.e i) ∘ σ from rfl, this, h7]
  simp [Units.smul_def]

/-- the permutation `(0,1,6,2,4,3,5)`. -/
noncomputable def sig0 : Equiv.Perm (Fin 7) := Equiv.ofBijective (![0, 1, 6, 2, 4, 3, 5] : Fin 7 → Fin 7) (by decide)

theorem sign_sig0 : Equiv.Perm.sign sig0 = -1 := by decide

theorem volN_Ef (p : E3 × Y.ah.Y) : volN Y p (Ef Y p) = -1 := by
  have hf : (fun i => adaptedMap Y p (Ef Y p i)) =
      fun i => (![1, 1, -1, 1, -1, 1, -1] : Fin 7 → ℝ) i • E7.e ((![0, 1, 6, 2, 4, 3, 5] : Fin 7 → Fin 7) i) := by
    funext i
    fin_cases i
    · simp [Ef, Xi_X0]
    · simp [Ef, Xi_X1]
    · simp [Ef, Xi_X2]
    · simp [Ef, Xi_F0]
    · simp [Ef, Xi_F1]
    · simp [Ef, Xi_F2]
    · simp [Ef, Xi_F3]
  rw [volN, volΞ_apply, hf, AlternatingMap.map_smul_univ]
  have h1 := vol0_perm sig0
  rw [sign_sig0] at h1
  have h3 : (fun i => E7.e (sig0 i)) = fun i => E7.e ((![0, 1, 6, 2, 4, 3, 5] : Fin 7 → Fin 7) i) := rfl
  rw [h3] at h1
  rw [h1]
  simp [Fin.prod_univ_seven]

/-- the sign of a tuple of indices (`0` unless it is a permutation). -/
noncomputable def sgn (τ : Fin 7 → Fin 7) : ℤ :=
  if h : Function.Bijective τ then (Equiv.Perm.sign (Equiv.ofBijective τ h) : ℤ) else 0

theorem volN_comp (p : E3 × Y.ah.Y) (τ : Fin 7 → Fin 7) :
    volN Y p (fun i => Ef Y p (τ i)) = -(sgn τ : ℝ) := by
  by_cases h : Function.Bijective τ
  · have h1 := vol0_perm (Equiv.ofBijective τ h)
    have hf : (fun i => adaptedMap Y p (Ef Y p (τ i))) =
        fun i => (![1, 1, -1, 1, -1, 1, -1] : Fin 7 → ℝ) (τ i) •
          E7.e ((![0, 1, 6, 2, 4, 3, 5] : Fin 7 → Fin 7) (τ i)) := by
      funext i
      generalize τ i = k
      fin_cases k
      · simp [Ef, Xi_X0]
      · simp [Ef, Xi_X1]
      · simp [Ef, Xi_X2]
      · simp [Ef, Xi_F0]
      · simp [Ef, Xi_F1]
      · simp [Ef, Xi_F2]
      · simp [Ef, Xi_F3]
    rw [volN, volΞ_apply, hf, AlternatingMap.map_smul_univ]
    have h2 := vol0_perm (sig0 * Equiv.ofBijective τ h)
    rw [map_mul, sign_sig0] at h2
    have h3 : (fun i => E7.e ((sig0 * Equiv.ofBijective τ h) i)) =
        fun i => E7.e ((![0, 1, 6, 2, 4, 3, 5] : Fin 7 → Fin 7) (τ i)) := rfl
    rw [h3] at h2
    rw [h2]
    have h4 : ∏ i, (![1, 1, -1, 1, -1, 1, -1] : Fin 7 → ℝ) (τ i) = -1 := by
      have := Equiv.prod_comp (Equiv.ofBijective τ h) (fun k => (![1, 1, -1, 1, -1, 1, -1] : Fin 7 → ℝ) k)
      simp only [Equiv.ofBijective_apply] at this
      rw [this]; simp [Fin.prod_univ_seven]
    rw [h4, sgn, dif_pos h]
    simp [Units.smul_def]
  · -- not a permutation: two equal entries
    have hni : ¬ Function.Injective τ := fun hi => h ⟨hi, Finite.injective_iff_surjective.1 hi⟩
    simp only [Function.Injective, not_forall] at hni
    obtain ⟨a, b, hab, hne⟩ := hni
    have : volN Y p (fun i => Ef Y p (τ i)) = 0 := by
      exact (volN Y p).map_eq_zero_of_eq (fun i => Ef Y p (τ i)) (by simp only [hab]) hne
    rw [this, sgn, dif_neg h]; simp

theorem starV_comp (p : E3 × Y.ah.Y) (α : Alt 1) (ρ : Fin 6 → Fin 7) :
    starφ (phiN Y p) one_add_six α (fun i => Ef Y p (ρ i)) =
      -∑ m : Fin 7, (sgn (Fin.cons m ρ) : ℝ) * α ![Ef Y p m] := by
  rw [starφ_one_frame, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  have h : (Fin.cons (Ef Y p m) (fun i => Ef Y p (ρ i)) : Fin 7 → E7) =
      fun i => Ef Y p ((Fin.cons m ρ : Fin 7 → Fin 7) i) := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  rw [h, volN_comp]
  ring

/-- `ι_{X₂}ι_{X₁}κ (F₀,…,F₃) = −α(X₀)` for `κ = ∗α`. -/
theorem starV_X12 (p : E3 × Y.ah.Y) (α : Alt 1) :
    starφ (phiN Y p) one_add_six α ![Ef Y p 1, Ef Y p 2, Ef Y p 3, Ef Y p 4, Ef Y p 5, Ef Y p 6] =
      -α ![Xv 0] := by
  have h := starV_comp Y p α ![1, 2, 3, 4, 5, 6]
  have e : (fun i => Ef Y p ((![1, 2, 3, 4, 5, 6] : Fin 6 → Fin 7) i)) =
      ![Ef Y p 1, Ef Y p 2, Ef Y p 3, Ef Y p 4, Ef Y p 5, Ef Y p 6] := by
    funext i; fin_cases i <;> rfl
  rw [e] at h
  rw [h]
  simp only [Fin.sum_univ_seven]
  have a0 : sgn (Fin.cons 0 (![1, 2, 3, 4, 5, 6] : Fin 6 → Fin 7)) = 1 := by decide
  have a1 : sgn (Fin.cons 1 (![1, 2, 3, 4, 5, 6] : Fin 6 → Fin 7)) = 0 := by decide
  have a2 : sgn (Fin.cons 2 (![1, 2, 3, 4, 5, 6] : Fin 6 → Fin 7)) = 0 := by decide
  have a3 : sgn (Fin.cons 3 (![1, 2, 3, 4, 5, 6] : Fin 6 → Fin 7)) = 0 := by decide
  have a4 : sgn (Fin.cons 4 (![1, 2, 3, 4, 5, 6] : Fin 6 → Fin 7)) = 0 := by decide
  have a5 : sgn (Fin.cons 5 (![1, 2, 3, 4, 5, 6] : Fin 6 → Fin 7)) = 0 := by decide
  have a6 : sgn (Fin.cons 6 (![1, 2, 3, 4, 5, 6] : Fin 6 → Fin 7)) = 0 := by decide
  rw [a0, a1, a2, a3, a4, a5, a6]
  simp [Ef]

/-- `ι_{X₂}ι_{X₀}κ (F₀,…,F₃) = α(X₁)`. -/
theorem starV_X02 (p : E3 × Y.ah.Y) (α : Alt 1) :
    starφ (phiN Y p) one_add_six α ![Ef Y p 0, Ef Y p 2, Ef Y p 3, Ef Y p 4, Ef Y p 5, Ef Y p 6] = α ![Ef Y p 1] := by
  have h := starV_comp Y p α ![0, 2, 3, 4, 5, 6]
  have e : (fun i => Ef Y p ((![0, 2, 3, 4, 5, 6] : Fin 6 → Fin 7) i)) =
      ![Ef Y p 0, Ef Y p 2, Ef Y p 3, Ef Y p 4, Ef Y p 5, Ef Y p 6] := by
    funext i; fin_cases i <;> rfl
  rw [e] at h
  rw [h]
  simp only [Fin.sum_univ_seven]
  have a0 : sgn (Fin.cons 0 (![0, 2, 3, 4, 5, 6] : Fin 6 → Fin 7)) = 0 := by decide
  have a1 : sgn (Fin.cons 1 (![0, 2, 3, 4, 5, 6] : Fin 6 → Fin 7)) = -1 := by decide
  have a2 : sgn (Fin.cons 2 (![0, 2, 3, 4, 5, 6] : Fin 6 → Fin 7)) = 0 := by decide
  have a3 : sgn (Fin.cons 3 (![0, 2, 3, 4, 5, 6] : Fin 6 → Fin 7)) = 0 := by decide
  have a4 : sgn (Fin.cons 4 (![0, 2, 3, 4, 5, 6] : Fin 6 → Fin 7)) = 0 := by decide
  have a5 : sgn (Fin.cons 5 (![0, 2, 3, 4, 5, 6] : Fin 6 → Fin 7)) = 0 := by decide
  have a6 : sgn (Fin.cons 6 (![0, 2, 3, 4, 5, 6] : Fin 6 → Fin 7)) = 0 := by decide
  rw [a0, a1, a2, a3, a4, a5, a6]
  simp

/-- `ι_{X₁}ι_{X₀}κ (F₀,…,F₃) = −α(X₂)`. -/
theorem starV_X01 (p : E3 × Y.ah.Y) (α : Alt 1) :
    starφ (phiN Y p) one_add_six α ![Ef Y p 0, Ef Y p 1, Ef Y p 3, Ef Y p 4, Ef Y p 5, Ef Y p 6] = -α ![Ef Y p 2] := by
  have h := starV_comp Y p α ![0, 1, 3, 4, 5, 6]
  have e : (fun i => Ef Y p ((![0, 1, 3, 4, 5, 6] : Fin 6 → Fin 7) i)) =
      ![Ef Y p 0, Ef Y p 1, Ef Y p 3, Ef Y p 4, Ef Y p 5, Ef Y p 6] := by
    funext i; fin_cases i <;> rfl
  rw [e] at h
  rw [h]
  simp only [Fin.sum_univ_seven]
  have a0 : sgn (Fin.cons 0 (![0, 1, 3, 4, 5, 6] : Fin 6 → Fin 7)) = 0 := by decide
  have a1 : sgn (Fin.cons 1 (![0, 1, 3, 4, 5, 6] : Fin 6 → Fin 7)) = 0 := by decide
  have a2 : sgn (Fin.cons 2 (![0, 1, 3, 4, 5, 6] : Fin 6 → Fin 7)) = 1 := by decide
  have a3 : sgn (Fin.cons 3 (![0, 1, 3, 4, 5, 6] : Fin 6 → Fin 7)) = 0 := by decide
  have a4 : sgn (Fin.cons 4 (![0, 1, 3, 4, 5, 6] : Fin 6 → Fin 7)) = 0 := by decide
  have a5 : sgn (Fin.cons 5 (![0, 1, 3, 4, 5, 6] : Fin 6 → Fin 7)) = 0 := by decide
  have a6 : sgn (Fin.cons 6 (![0, 1, 3, 4, 5, 6] : Fin 6 → Fin 7)) = 0 := by decide
  rw [a0, a1, a2, a3, a4, a5, a6]
  simp

/-- `κ(X₀,X₁,X₂,ιF₁,ιF₂,ιF₃) = α(ιF₀)`. -/
theorem starV_Y0 (p : E3 × Y.ah.Y) (α : Alt 1) :
    starφ (phiN Y p) one_add_six α ![Ef Y p 0, Ef Y p 1, Ef Y p 2, Ef Y p 4, Ef Y p 5, Ef Y p 6] = α ![Ef Y p 3] := by
  have h := starV_comp Y p α ![0, 1, 2, 4, 5, 6]
  have e : (fun i => Ef Y p ((![0, 1, 2, 4, 5, 6] : Fin 6 → Fin 7) i)) =
      ![Ef Y p 0, Ef Y p 1, Ef Y p 2, Ef Y p 4, Ef Y p 5, Ef Y p 6] := by
    funext i; fin_cases i <;> rfl
  rw [e] at h
  rw [h]
  simp only [Fin.sum_univ_seven]
  have a0 : sgn (Fin.cons 0 (![0, 1, 2, 4, 5, 6] : Fin 6 → Fin 7)) = 0 := by decide
  have a1 : sgn (Fin.cons 1 (![0, 1, 2, 4, 5, 6] : Fin 6 → Fin 7)) = 0 := by decide
  have a2 : sgn (Fin.cons 2 (![0, 1, 2, 4, 5, 6] : Fin 6 → Fin 7)) = 0 := by decide
  have a3 : sgn (Fin.cons 3 (![0, 1, 2, 4, 5, 6] : Fin 6 → Fin 7)) = -1 := by decide
  have a4 : sgn (Fin.cons 4 (![0, 1, 2, 4, 5, 6] : Fin 6 → Fin 7)) = 0 := by decide
  have a5 : sgn (Fin.cons 5 (![0, 1, 2, 4, 5, 6] : Fin 6 → Fin 7)) = 0 := by decide
  have a6 : sgn (Fin.cons 6 (![0, 1, 2, 4, 5, 6] : Fin 6 → Fin 7)) = 0 := by decide
  rw [a0, a1, a2, a3, a4, a5, a6]
  simp

/-- `κ(X₀,X₁,X₂,ιF₀,ιF₂,ιF₃) = −α(ιF₁)`. -/
theorem starV_Y1 (p : E3 × Y.ah.Y) (α : Alt 1) :
    starφ (phiN Y p) one_add_six α ![Ef Y p 0, Ef Y p 1, Ef Y p 2, Ef Y p 3, Ef Y p 5, Ef Y p 6] = -α ![Ef Y p 4] := by
  have h := starV_comp Y p α ![0, 1, 2, 3, 5, 6]
  have e : (fun i => Ef Y p ((![0, 1, 2, 3, 5, 6] : Fin 6 → Fin 7) i)) =
      ![Ef Y p 0, Ef Y p 1, Ef Y p 2, Ef Y p 3, Ef Y p 5, Ef Y p 6] := by
    funext i; fin_cases i <;> rfl
  rw [e] at h
  rw [h]
  simp only [Fin.sum_univ_seven]
  have a0 : sgn (Fin.cons 0 (![0, 1, 2, 3, 5, 6] : Fin 6 → Fin 7)) = 0 := by decide
  have a1 : sgn (Fin.cons 1 (![0, 1, 2, 3, 5, 6] : Fin 6 → Fin 7)) = 0 := by decide
  have a2 : sgn (Fin.cons 2 (![0, 1, 2, 3, 5, 6] : Fin 6 → Fin 7)) = 0 := by decide
  have a3 : sgn (Fin.cons 3 (![0, 1, 2, 3, 5, 6] : Fin 6 → Fin 7)) = 0 := by decide
  have a4 : sgn (Fin.cons 4 (![0, 1, 2, 3, 5, 6] : Fin 6 → Fin 7)) = 1 := by decide
  have a5 : sgn (Fin.cons 5 (![0, 1, 2, 3, 5, 6] : Fin 6 → Fin 7)) = 0 := by decide
  have a6 : sgn (Fin.cons 6 (![0, 1, 2, 3, 5, 6] : Fin 6 → Fin 7)) = 0 := by decide
  rw [a0, a1, a2, a3, a4, a5, a6]
  simp

/-- `κ(X₀,X₁,X₂,ιF₀,ιF₁,ιF₃) = α(ιF₂)`. -/
theorem starV_Y2 (p : E3 × Y.ah.Y) (α : Alt 1) :
    starφ (phiN Y p) one_add_six α ![Ef Y p 0, Ef Y p 1, Ef Y p 2, Ef Y p 3, Ef Y p 4, Ef Y p 6] = α ![Ef Y p 5] := by
  have h := starV_comp Y p α ![0, 1, 2, 3, 4, 6]
  have e : (fun i => Ef Y p ((![0, 1, 2, 3, 4, 6] : Fin 6 → Fin 7) i)) =
      ![Ef Y p 0, Ef Y p 1, Ef Y p 2, Ef Y p 3, Ef Y p 4, Ef Y p 6] := by
    funext i; fin_cases i <;> rfl
  rw [e] at h
  rw [h]
  simp only [Fin.sum_univ_seven]
  have a0 : sgn (Fin.cons 0 (![0, 1, 2, 3, 4, 6] : Fin 6 → Fin 7)) = 0 := by decide
  have a1 : sgn (Fin.cons 1 (![0, 1, 2, 3, 4, 6] : Fin 6 → Fin 7)) = 0 := by decide
  have a2 : sgn (Fin.cons 2 (![0, 1, 2, 3, 4, 6] : Fin 6 → Fin 7)) = 0 := by decide
  have a3 : sgn (Fin.cons 3 (![0, 1, 2, 3, 4, 6] : Fin 6 → Fin 7)) = 0 := by decide
  have a4 : sgn (Fin.cons 4 (![0, 1, 2, 3, 4, 6] : Fin 6 → Fin 7)) = 0 := by decide
  have a5 : sgn (Fin.cons 5 (![0, 1, 2, 3, 4, 6] : Fin 6 → Fin 7)) = -1 := by decide
  have a6 : sgn (Fin.cons 6 (![0, 1, 2, 3, 4, 6] : Fin 6 → Fin 7)) = 0 := by decide
  rw [a0, a1, a2, a3, a4, a5, a6]
  simp

/-- `κ(X₀,X₁,X₂,ιF₀,ιF₁,ιF₂) = −α(ιF₃)`. -/
theorem starV_Y3 (p : E3 × Y.ah.Y) (α : Alt 1) :
    starφ (phiN Y p) one_add_six α ![Ef Y p 0, Ef Y p 1, Ef Y p 2, Ef Y p 3, Ef Y p 4, Ef Y p 5] = -α ![Ef Y p 6] := by
  have h := starV_comp Y p α ![0, 1, 2, 3, 4, 5]
  have e : (fun i => Ef Y p ((![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 7) i)) =
      ![Ef Y p 0, Ef Y p 1, Ef Y p 2, Ef Y p 3, Ef Y p 4, Ef Y p 5] := by
    funext i; fin_cases i <;> rfl
  rw [e] at h
  rw [h]
  simp only [Fin.sum_univ_seven]
  have a0 : sgn (Fin.cons 0 (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 7)) = 0 := by decide
  have a1 : sgn (Fin.cons 1 (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 7)) = 0 := by decide
  have a2 : sgn (Fin.cons 2 (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 7)) = 0 := by decide
  have a3 : sgn (Fin.cons 3 (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 7)) = 0 := by decide
  have a4 : sgn (Fin.cons 4 (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 7)) = 0 := by decide
  have a5 : sgn (Fin.cons 5 (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 7)) = 0 := by decide
  have a6 : sgn (Fin.cons 6 (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 7)) = 1 := by decide
  rw [a0, a1, a2, a3, a4, a5, a6]
  simp

end CoreStep1AuxB
end Existence
end EinsteinSmallDiameter
