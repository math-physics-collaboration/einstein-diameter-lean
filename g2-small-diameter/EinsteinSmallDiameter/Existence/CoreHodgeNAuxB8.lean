import EinsteinSmallDiameter.Existence.CoreHodgeNAuxB7
import EinsteinSmallDiameter.Existence.CoreStep1Aux

/-!
# Helpers for `CoreHodgeN.lean`, second group, part 8

Pointwise `∗ ι_{Xᵢ} = (-1)^k ε_i ∗` (`star_curry`, `curry_star`, with `ε_i = Eop`), the Leibniz rule
`d(ε_i θ) = -ε_i dθ` (`leib_E`) and the pointwise form of the lemma `contractX_codiffN` (`cc_pt`).
-/

open scoped ContDiff Manifold Topology InnerProductSpace
open Set Bundle

namespace EinsteinSmallDiameter
namespace Existence
namespace CoreHodgeNAuxB
open Construction CoreProduct CoreFrame

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (Y : CoreY)

theorem neg_one_pow_mul_seven {a b : ℕ} (h : a + b = 7) : (-1 : ℝ) ^ (a * b) = 1 := by
  rcases Nat.even_or_odd a with ha | ha
  · exact (ha.mul_right b).neg_one_pow
  · have : Even b := by
      rcases Nat.even_or_odd b with h' | h'
      · exact h'
      · exfalso; obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := h'; omega
    exact (this.mul_left a).neg_one_pow

/-- `ε_i = dxⁱ ∧ ·` at `p`, as the standard `ε_{ΞXᵢ}` transported by `Ξ`. -/
noncomputable def Eop (p : E3 × Y.ah.Y) (i : Fin 3) (m : ℕ) (α : Alt m) : Alt (m + 1) :=
  pullAlt (adaptedMap Y p : E7 →L[ℝ] E7)
    (TauCeti.wedgeCovector (adaptedMap Y p (Xv i)) m
      (pullAlt (((adaptedMap Y p).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) α))

theorem pullAlt_curry_b {k : ℕ} (B : E7 →L[ℝ] E7) (f : Alt (k + 1)) (Z : E7) :
    (pullAlt B f).curryLeft Z = pullAlt B (f.curryLeft (B Z)) := by
  ext v
  simp only [ContinuousAlternatingMap.curryLeft_apply_apply, pullAlt_apply]
  congr 1
  funext i
  refine Fin.cases ?_ ?_ i <;> simp

/-- **`∗ ι_{Xᵢ} α = (-1)^k ε_i ∗ α`** at `p`, for `α` a `(k+1)`-form (`ι_X` and `∗` of the product
frame; the library's `curryLeftFlipL_eq_smul_formHodgeStar_wedgeCovector_formHodgeStar`). -/
theorem star_curry (p : E3 × Y.ah.Y) (i : Fin 3) {k m : ℕ} (h : k + 1 + m = Module.finrank ℝ E7)
    (h'' : k + (m + 1) = Module.finrank ℝ E7) (α : Alt (k + 1)) :
    starφ (phiN Y p) h'' (α.curryLeft (Xv i)) =
      (-1 : ℝ) ^ k • Eop Y p i m (starφ (phiN Y p) h α) := by
  have h7 : k + 1 + m = 7 := h.trans G2.finrank_E7.out
  have h' : m + 1 + k = Module.finrank ℝ E7 := by rw [G2.finrank_E7.out]; omega
  set Ξ : E7 →L[ℝ] E7 := (adaptedMap Y p : E7 →L[ℝ] E7) with hΞ
  set B : E7 →L[ℝ] E7 := ((adaptedMap Y p).symm : E7 →L[ℝ] E7) with hB
  set A : Alt (k + 1) := pullAlt B α with hA
  have hα : α = pullAlt Ξ A := (pullAlt_pullAlt_symm _ _).symm
  have e1 : pullAlt B (α.curryLeft (Xv i)) = A.curryLeft (Ξ (Xv i)) := by
    conv_lhs => rw [hα]
    rw [pullAlt_curry_b, hΞ, hB]
    exact pullAlt_symm_pullAlt _ _
  rw [starφ_phiN, e1, starφ_phiN, Eop]
  have hlib := G2.o7.curryLeftFlipL_eq_smul_formHodgeStar_wedgeCovector_formHodgeStar
    (Ξ (Xv i)) (k := k) (l := m) h h' A
  have key : G2.o7.formHodgeStar h'' (A.curryLeft (Ξ (Xv i))) =
      (-1 : ℝ) ^ k • TauCeti.wedgeCovector (Ξ (Xv i)) m (G2.o7.formHodgeStar h A) := by
    have h2 : A.curryLeft (Ξ (Xv i)) = ContinuousAlternatingMap.curryLeftFlipL (n := k) (Ξ (Xv i)) A := rfl
    rw [h2, hlib, map_smul, G2.o7.formHodgeStar_formHodgeStar h' h'']
    rw [smul_smul, ← pow_add]
    have e7 : (-1 : ℝ) ^ ((m + 1) * k) = 1 := by
      rw [mul_comm]; exact neg_one_pow_mul_seven (by omega)
    have : (-1 : ℝ) ^ (7 * k + (m + 1) * k) = (-1) ^ k := by
      rw [pow_add, e7, mul_one, pow_mul]
      norm_num
    rw [this]
  rw [key, pullAlt_symm_pullAlt]
  ext v
  rfl
/-- `ι_{Xᵢ} ∗ γ = (-1)^k ∗ ε_i γ` at `p`. -/
theorem curry_star (p : E3 × Y.ah.Y) (i : Fin 3) {k m : ℕ} (h : m + (k + 1) = Module.finrank ℝ E7)
    (h2 : m + 1 + k = Module.finrank ℝ E7) (γ : Alt m) :
    (starφ (phiN Y p) h γ).curryLeft (Xv i) =
      (-1 : ℝ) ^ k • starφ (phiN Y p) h2 (Eop Y p i m γ) := by
  have h1 : k + 1 + m = Module.finrank ℝ E7 := by rw [G2.finrank_E7.out] at h ⊢; omega
  have h3 : k + (m + 1) = Module.finrank ℝ E7 := by rw [G2.finrank_E7.out] at h ⊢; omega
  have hs := star_curry Y p i h1 h3 (starφ (phiN Y p) h γ)
  rw [starφ_starφ Y p h h1] at hs
  have := congrArg (starφ (phiN Y p) h2) hs
  rw [starφ_starφ Y p h3 h2, starφ_smul_b (phiN Y p) h2 ((-1 : ℝ) ^ k) (Eop Y p i m γ)] at this
  exact this

theorem dxN_eq_flat (p : E3 × Y.ah.Y) (i : Fin 3) :
    atPoint (dxN Y i) p = pullAlt (adaptedMap Y p : E7 →L[ℝ] E7) (G2.flat (adaptedMap Y p (Xv i))) := by
  ext v
  have hv : v = ![v 0] := by ext j; fin_cases j; rfl
  rw [hv, dxN_apply, pullAlt_apply]
  show _ = ⟪adaptedMap Y p (Xv i), adaptedMap Y p (![v 0] 0)⟫_ℝ
  rw [inner_adaptedMap]
  simp only [CoreHodgeNAuxA3.chna_adaptedCoords_Xv, Matrix.cons_val_zero]
  rw [Finset.sum_eq_single (⟨i, by have := i.2; omega⟩ : Fin 7)]
  · simp [adaptedCoords]
  · intro c _ hc
    rw [if_neg, zero_mul]
    intro h; apply hc; exact Fin.ext h
  · simp

theorem Eop_apply (p : E3 × Y.ah.Y) (i : Fin 3) (m : ℕ) (α : Alt m) (w : Fin (m + 1) → E7) :
    Eop Y p i m α w = (atPoint (dxN Y i) p).wedge α (w ∘ Fin.cast (Nat.add_comm 1 m)) := by
  unfold Eop
  rw [pullAlt_apply, G2.wedgeCovector_eq_wedge, dxN_eq_flat]
  have h := ContinuousAlternatingMap.wedge_compContinuousLinearMap (adaptedMap Y p : E7 →L[ℝ] E7)
    (G2.flat (adaptedMap Y p (Xv i))) (pullAlt (((adaptedMap Y p).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) α)
  have h2 : (G2.flat (adaptedMap Y p (Xv i))).compContinuousLinearMap (adaptedMap Y p : E7 →L[ℝ] E7) =
      pullAlt (adaptedMap Y p : E7 →L[ℝ] E7) (G2.flat (adaptedMap Y p (Xv i))) := rfl
  have h3 : (pullAlt (((adaptedMap Y p).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) α).compContinuousLinearMap
      (adaptedMap Y p : E7 →L[ℝ] E7) = α := pullAlt_pullAlt_symm _ _
  rw [h2, h3] at h
  have := congrArg (fun f => f (w ∘ Fin.cast (Nat.add_comm 1 m))) h
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply] at this
  exact this.symm
theorem mextDeriv_degree_cast {a b : ℕ} (h : a = b) {φ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ a}
    {ψ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ b}
    (hφψ : ∀ y u, φ y u = ψ y (u ∘ Fin.cast h.symm)) (x : E3 × Y.ah.Y)
    (v : Fin (a + 1) → TangentSpace 𝓘₇ x) :
    TauCeti.mextDeriv φ x v = TauCeti.mextDeriv ψ x (v ∘ Fin.cast (congrArg (· + 1) h).symm) := by
  subst h
  have hφψ' : φ = ψ := funext fun y ↦ ContinuousAlternatingMap.ext fun u ↦ by
    rw [hφψ, Fin.cast_refl, Function.comp_id]
  rw [hφψ', Fin.cast_refl, Function.comp_id]

theorem leib_E (i : Fin 3) {l : ℕ} (θ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ l)
    (hθ : TauCeti.IsSmoothForm 𝓘₇ ∞ θ) (F : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (l + 1))
    (hF : ∀ p, atPoint F p = Eop Y p i l (atPoint θ p)) (q : E3 × Y.ah.Y) (w : Fin (l + 1 + 1) → E7) :
    atPoint (TauCeti.mextDeriv F) q w =
      -(Eop Y q i (l + 1) (atPoint (TauCeti.mextDeriv θ) q) w) := by
  have hdx := CoreStep1Aux.dxN_smooth Y i
  let φs : TauCeti.SmoothForm 𝓘₇ (E3 × Y.ah.Y) ℝ 1 := ⟨dxN Y i, hdx.mem_smoothBundleForms⟩
  let ψs : TauCeti.SmoothForm 𝓘₇ (E3 × Y.ah.Y) ℝ l := ⟨θ, hθ.mem_smoothBundleForms⟩
  have h1 := mextDeriv_degree_cast Y (Nat.add_comm l 1 : l + 1 = 1 + l)
    (φ := F) (ψ := TauCeti.RoughForm.wedge (dxN Y i) θ) ?_ q w
  · show TauCeti.mextDeriv F q w = _
    rw [h1]
    have h2 := TauCeti.SmoothForm.mextDeriv_wedge_apply φs ψs q
      (w ∘ Fin.cast (congrArg (· + 1) (Nat.add_comm l 1 : l + 1 = 1 + l)).symm)
    have hcl : TauCeti.mextDeriv φs.val = 0 := CoreStep1Aux.dxN_closed Y i
    have hv : φs.val = dxN Y i := rfl
    rw [hcl] at h2
    simp only [hv] at h2
    have z : TauCeti.RoughForm.wedge (0 : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (1 + 1)) ψs.val = 0 :=
      TauCeti.RoughForm.wedge_zero_left _
    rw [h2, z]
    have h3 := Eop_apply Y q i (l + 1) (atPoint (TauCeti.mextDeriv θ) q) w
    rw [h3]
    simp only [Pi.zero_apply, pow_one, neg_smul, one_smul]
    refine (zero_add _).trans ?_
    simp
    rfl
  · intro y u
    have := Eop_apply Y y i l (atPoint θ y) u
    rw [← hF y] at this
    exact this
theorem cc_pt (i : Fin 3) {k l : ℕ} (h1 : k + 1 + 1 + l = Module.finrank ℝ E7)
    (h2 : l + 1 + (k + 1) = Module.finrank ℝ E7) (h1' : k + 1 + (l + 1) = Module.finrank ℝ E7)
    (h2' : l + 1 + 1 + k = Module.finrank ℝ E7)
    (ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (k + 1 + 1))
    (θ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ l)
    (hθd : ∀ p, atPoint θ p = starφ (phiN Y p) h1 (atPoint ζ p))
    (hθ : TauCeti.IsSmoothForm 𝓘₇ ∞ θ)
    (ψ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (l + 1))
    (hψd : ∀ p, atPoint ψ p = starφ (phiN Y p) h1' (atPoint (contractX Y i ζ) p))
    (q : E3 × Y.ah.Y) :
    (((-1 : ℝ) ^ (k + 1 + 1)) • starφ (phiN Y q) h2 (atPoint (TauCeti.mextDeriv θ) q)).curryLeft (Xv i) =
      -(((-1 : ℝ) ^ (k + 1)) • starφ (phiN Y q) h2' (atPoint (TauCeti.mextDeriv ψ) q)) := by
  set F : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (l + 1) := fun p => Eop Y p i l (atPoint θ p) with hF
  have hFa : ∀ p, atPoint F p = Eop Y p i l (atPoint θ p) := fun p => rfl
  have hψF : ψ = ((-1 : ℝ) ^ (k + 1)) • F := by
    funext p
    have := star_curry Y p i (k := k + 1) (m := l) h1 h1' (atPoint ζ p)
    rw [← hθd p] at this
    have e : atPoint ψ p = ((-1 : ℝ) ^ (k + 1)) • Eop Y p i l (atPoint θ p) := by
      rw [hψd p]; exact this
    exact e
  have hdF : ∀ w, atPoint (TauCeti.mextDeriv F) q w =
      -(Eop Y q i (l + 1) (atPoint (TauCeti.mextDeriv θ) q) w) := fun w =>
    leib_E Y i θ hθ F hFa q w
  have hdψ : atPoint (TauCeti.mextDeriv ψ) q =
      -(((-1 : ℝ) ^ (k + 1)) • Eop Y q i (l + 1) (atPoint (TauCeti.mextDeriv θ) q)) := by
    rw [hψF, TauCeti.mextDeriv_smul]
    ext w
    show ((-1 : ℝ) ^ (k + 1)) * (atPoint (TauCeti.mextDeriv F) q w) = _
    rw [hdF]
    simp
  rw [hdψ]
  have hc := curry_star Y q i (k := k) (m := l + 1) h2 h2' (atPoint (TauCeti.mextDeriv θ) q)
  have e1 : (((-1 : ℝ) ^ (k + 1 + 1)) • starφ (phiN Y q) h2 (atPoint (TauCeti.mextDeriv θ) q)).curryLeft (Xv i) =
      ((-1 : ℝ) ^ (k + 1 + 1)) • (starφ (phiN Y q) h2 (atPoint (TauCeti.mextDeriv θ) q)).curryLeft (Xv i) := by
    ext v; rfl
  rw [e1, hc, smul_smul, starφ_neg_b (phiN Y q) h2',
    starφ_smul_b (phiN Y q) h2' ((-1 : ℝ) ^ (k + 1))]
  simp only [smul_neg, smul_smul, neg_neg]
  congr 1
  ring

end CoreHodgeNAuxB
end Existence
end EinsteinSmallDiameter
