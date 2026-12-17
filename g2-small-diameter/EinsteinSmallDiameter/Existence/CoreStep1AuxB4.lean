import EinsteinSmallDiameter.Existence.CoreStep1AuxB3

/-!
# The `Y`-slice of `∗_N α` (helper of `CoreStep1.lean`, lemma `codiff1_d_eq_neg_prodLaplacian`)

`volY_F` (`vol_Y(F₀..F₃) = −1`), `V4_eq` (`vol_N(X₀,X₁,X₂,ι·) = vol_Y`), `alt_move3`, and
`kap3_apply`: `(∗_Nα)(X₀,X₁,X₂,ιw) = −Σ_c α(ιF_c) vol_Y(F_c, w)`.
-/

open scoped ContDiff Manifold Topology InnerProductSpace
open Set Bundle
namespace EinsteinSmallDiameter
namespace Existence
namespace CoreStep1AuxB
open Construction CoreProduct CoreFrame G2
local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)
variable (Y : CoreY)

/-- `vol_Y(F₀,…,F₃) = −1` for the adapted frame (from `W_wedge`, `W₀ = f⁰¹ − f²³`). -/
theorem volY_F (y : Y.ah.Y) :
    TauCeti.riemannianVolumeForm Y.ah.orientation y
      (fun k : Fin 4 => (adaptedBasis Y y k : TangentSpace 𝓘₄ y)) = -1 := by
  set F := adaptedBasis Y y with hF
  set s := TauCeti.riemannianVolumeForm Y.ah.orientation y (fun k : Fin 4 => (F k : TangentSpace 𝓘₄ y)) with hs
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
  have oi := fun i j => orthonormal_iff_ite.1 F.orthonormal i j
  have W01 : (Y.ah.W 0).val y ![F 0, F 1] = 1 := by
    have := (adaptedBasis_spec Y y (F 0) (F 1)).1
    simp only [hF, oi] at this
    simpa using this
  have W23 : (Y.ah.W 0).val y ![F 2, F 3] = -1 := by
    have := (adaptedBasis_spec Y y (F 2) (F 3)).1
    simp only [hF, oi] at this
    simpa using this
  have W02 : (Y.ah.W 0).val y ![F 0, F 2] = 0 := by
    have := (adaptedBasis_spec Y y (F 0) (F 2)).1
    simp only [hF, oi] at this
    simpa using this
  have W13 : (Y.ah.W 0).val y ![F 1, F 3] = 0 := by
    have := (adaptedBasis_spec Y y (F 1) (F 3)).1
    simp only [hF, oi] at this
    simpa using this
  have W03 : (Y.ah.W 0).val y ![F 0, F 3] = 0 := by
    have := (adaptedBasis_spec Y y (F 0) (F 3)).1
    simp only [hF, oi] at this
    simpa using this
  have W12 : (Y.ah.W 0).val y ![F 1, F 2] = 0 := by
    have := (adaptedBasis_spec Y y (F 1) (F 2)).1
    simp only [hF, oi] at this
    simpa using this
  have W10 : (Y.ah.W 0).val y ![F 1, F 0] = -1 := by
    have := (adaptedBasis_spec Y y (F 1) (F 0)).1
    simp only [hF, oi] at this
    simpa using this
  rw [W01, W23, W02, W13, W03, W12] at e
  norm_num at e
  linarith

theorem alt_eq_of_basis {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
    (F : OrthonormalBasis (Fin n) ℝ V) (a b : V [⋀^Fin n]→L[ℝ] ℝ)
    (h : a (fun k => F k) = b (fun k => F k)) : a = b := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  have h1 := a.toAlternatingMap.eq_smul_basis_det F.toBasis
  have h2 := b.toAlternatingMap.eq_smul_basis_det F.toBasis
  have hb : (⇑F.toBasis) = fun k => F k := by funext k; simp
  rw [hb] at h1 h2
  rw [h1, h2]
  have : a.toAlternatingMap (fun k => F k) = b.toAlternatingMap (fun k => F k) := h
  rw [this]

/-- `V₄(w) = vol_N(X₀,X₁,X₂,ιw₁,…,ιw₄)` as a 4-form on `T_yY`. -/
noncomputable def V4 (p : E3 × Y.ah.Y) : (TangentSpace 𝓘₄ p.2) [⋀^Fin 4]→L[ℝ] ℝ :=
  ((((volN Y p).curryLeft (Xv 0)).curryLeft (Xv 1)).curryLeft (Xv 2)).compContinuousLinearMap incYL

theorem V4_eq (p : E3 × Y.ah.Y) :
    V4 Y p = TauCeti.riemannianVolumeForm Y.ah.orientation p.2 := by
  refine alt_eq_of_basis (adaptedBasis Y p.2) _ _ ?_
  have h1 : V4 Y p (fun k => (adaptedBasis Y p.2) k) = volN Y p (Ef Y p) := by
    have : (Matrix.vecCons (Xv 0) (Matrix.vecCons (Xv 1) (Matrix.vecCons (Xv 2)
        (fun k : Fin 4 => incYL ((adaptedBasis Y p.2) k)))) : Fin 7 → E7) = Ef Y p := by
      funext i; fin_cases i <;> rfl
    have h0 : V4 Y p (fun k => (adaptedBasis Y p.2) k) =
        ((((volN Y p).curryLeft (Xv 0)).curryLeft (Xv 1)).curryLeft (Xv 2))
          (fun k : Fin 4 => incYL ((adaptedBasis Y p.2) k)) :=
      ContinuousAlternatingMap.compContinuousLinearMap_apply _ _ _
    rw [h0]
    simp only [ContinuousAlternatingMap.curryLeft_apply_apply]
    rw [this]
  rw [h1, volN_Ef]
  exact (volY_F Y p.2).symm

noncomputable def sig4 : Equiv.Perm (Fin 7) :=
  Equiv.ofBijective (![1, 2, 3, 0, 4, 5, 6] : Fin 7 → Fin 7) (by decide)

theorem sign_sig4 : Equiv.Perm.sign sig4 = -1 := by decide

theorem alt_move3 (T : Alt 7) (a b c d : E7) (r : Fin 3 → E7) :
    T (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d r : Fin 4 → E7) : Fin 5 → E7) : Fin 6 → E7) : Fin 7 → E7) =
      -T (Fin.cons b (Fin.cons c (Fin.cons d (Fin.cons a r : Fin 4 → E7) : Fin 5 → E7) : Fin 6 → E7) : Fin 7 → E7) := by
  have h1 := T.toAlternatingMap.map_perm
    (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d r : Fin 4 → E7) : Fin 5 → E7) : Fin 6 → E7) : Fin 7 → E7) sig4
  have h3 : ((Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d r : Fin 4 → E7) : Fin 5 → E7) : Fin 6 → E7) : Fin 7 → E7) ∘ ⇑sig4) =
      (Fin.cons b (Fin.cons c (Fin.cons d (Fin.cons a r : Fin 4 → E7) : Fin 5 → E7) : Fin 6 → E7) : Fin 7 → E7) := by
    funext i; fin_cases i <;> rfl
  rw [h3, sign_sig4] at h1
  change T _ = (-1 : ℤˣ) • T _ at h1
  rw [h1]
  simp [Units.smul_def]

theorem V4_apply (p : E3 × Y.ah.Y) (v : Fin 4 → TangentSpace 𝓘₄ p.2) :
    V4 Y p v = volN Y p (Fin.cons (Xv 0) (Fin.cons (Xv 1) (Fin.cons (Xv 2)
      (fun i : Fin 4 => incYL (v i)) : Fin 5 → E7) : Fin 6 → E7) : Fin 7 → E7) := by
  have h0 : V4 Y p v = ((((volN Y p).curryLeft (Xv 0)).curryLeft (Xv 1)).curryLeft (Xv 2))
      (fun k : Fin 4 => incYL (v k)) :=
    ContinuousAlternatingMap.compContinuousLinearMap_apply _ _ _
  rw [h0]
  simp only [ContinuousAlternatingMap.curryLeft_apply_apply]
  rfl

theorem kap3_apply (p : E3 × Y.ah.Y) (α : Alt 1) (w : Fin 3 → TangentSpace 𝓘₄ p.2) :
    starφ (phiN Y p) one_add_six α (Fin.cons (Xv 0) (Fin.cons (Xv 1) (Fin.cons (Xv 2)
        (fun i : Fin 3 => incYL (w i)) : Fin 4 → E7) : Fin 5 → E7) : Fin 6 → E7) =
      -∑ c : Fin 4, α ![incYL (Fv Y p.2 c)] *
        TauCeti.riemannianVolumeForm Y.ah.orientation p.2
          (Fin.cons (adaptedBasis Y p.2 c : TangentSpace 𝓘₄ p.2) w) := by
  rw [starφ_one_frame, Fin.sum_univ_seven]
  have z0 : volN Y p (Fin.cons (Ef Y p 0) (Fin.cons (Xv 0) (Fin.cons (Xv 1) (Fin.cons (Xv 2)
      (fun i : Fin 3 => incYL (w i)) : Fin 4 → E7) : Fin 5 → E7) : Fin 6 → E7) : Fin 7 → E7) = 0 :=
    (volN Y p).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  have z1 : volN Y p (Fin.cons (Ef Y p 1) (Fin.cons (Xv 0) (Fin.cons (Xv 1) (Fin.cons (Xv 2)
      (fun i : Fin 3 => incYL (w i)) : Fin 4 → E7) : Fin 5 → E7) : Fin 6 → E7) : Fin 7 → E7) = 0 :=
    (volN Y p).map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)
  have z2 : volN Y p (Fin.cons (Ef Y p 2) (Fin.cons (Xv 0) (Fin.cons (Xv 1) (Fin.cons (Xv 2)
      (fun i : Fin 3 => incYL (w i)) : Fin 4 → E7) : Fin 5 → E7) : Fin 6 → E7) : Fin 7 → E7) = 0 :=
    (volN Y p).map_eq_zero_of_eq _ (i := 0) (j := 3) rfl (by decide)
  have tc : ∀ c : Fin 4, volN Y p (Fin.cons (incYL (Fv Y p.2 c)) (Fin.cons (Xv 0) (Fin.cons (Xv 1)
      (Fin.cons (Xv 2) (fun i : Fin 3 => incYL (w i)) : Fin 4 → E7) : Fin 5 → E7) : Fin 6 → E7) : Fin 7 → E7) =
      -TauCeti.riemannianVolumeForm Y.ah.orientation p.2
          (Fin.cons (adaptedBasis Y p.2 c : TangentSpace 𝓘₄ p.2) w) := by
    intro c
    rw [alt_move3, ← V4_eq, V4_apply]
    have e4 : (Fin.cons (incYL (Fv Y p.2 c)) (fun i : Fin 3 => incYL (w i)) : Fin 4 → E7) =
        fun i : Fin 4 => incYL ((Fin.cons (adaptedBasis Y p.2 c : TangentSpace 𝓘₄ p.2) w : Fin 4 → TangentSpace 𝓘₄ p.2) i) := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;> rfl
    rw [e4]
  rw [z0, z1, z2, Fin.sum_univ_four]
  have t0 : volN Y p (Fin.cons (Ef Y p 3) (Fin.cons (Xv 0) (Fin.cons (Xv 1) (Fin.cons (Xv 2)
      (fun i : Fin 3 => incYL (w i)) : Fin 4 → E7) : Fin 5 → E7) : Fin 6 → E7) : Fin 7 → E7) = _ := tc 0
  have t1 : volN Y p (Fin.cons (Ef Y p 4) (Fin.cons (Xv 0) (Fin.cons (Xv 1) (Fin.cons (Xv 2)
      (fun i : Fin 3 => incYL (w i)) : Fin 4 → E7) : Fin 5 → E7) : Fin 6 → E7) : Fin 7 → E7) = _ := tc 1
  have t2 : volN Y p (Fin.cons (Ef Y p 5) (Fin.cons (Xv 0) (Fin.cons (Xv 1) (Fin.cons (Xv 2)
      (fun i : Fin 3 => incYL (w i)) : Fin 4 → E7) : Fin 5 → E7) : Fin 6 → E7) : Fin 7 → E7) = _ := tc 2
  have t3 : volN Y p (Fin.cons (Ef Y p 6) (Fin.cons (Xv 0) (Fin.cons (Xv 1) (Fin.cons (Xv 2)
      (fun i : Fin 3 => incYL (w i)) : Fin 4 → E7) : Fin 5 → E7) : Fin 6 → E7) : Fin 7 → E7) = _ := tc 3
  rw [t0, t1, t2, t3]
  have e3 : Ef Y p 3 = incYL (Fv Y p.2 0) := rfl
  have e4' : Ef Y p 4 = incYL (Fv Y p.2 1) := rfl
  have e5 : Ef Y p 5 = incYL (Fv Y p.2 2) := rfl
  have e6 : Ef Y p 6 = incYL (Fv Y p.2 3) := rfl
  rw [e3, e4', e5, e6]
  simp only [mul_zero, zero_add]
  ring

end CoreStep1AuxB
end Existence
end EinsteinSmallDiameter
