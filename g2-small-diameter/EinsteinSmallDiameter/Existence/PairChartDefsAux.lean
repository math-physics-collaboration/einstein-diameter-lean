import EinsteinSmallDiameter.Existence.PackageSpaces

/-!
# Helpers for `PairChartDefs.lean`

* `pcA_alt1_ext`, `pcA_alt0_ext`: extensionality of `1`-forms and `0`-forms on `ℝ⁷`;
* `pcA_coord`: the coordinate equivalence `Λ¹ × Λ⁰ ≃L ℝ⁸`;
* `pcF`: `Z ↦ topRatio_w(ι_Z a ∧ b)` (cast wedge `pcW` as in `SolvInstOpsAux5.lean`, where the
  conversion `3 + 4 = 7` is isolated: elaborating raw wedges against `Alt 7` inside equations
  exhausts memory), its linearity in `Z` (`pcF_lin`) and the bridge `pcF_eq` to the raw form.
-/

open Metric Set
open scoped NNReal ENNReal Manifold ContDiff RealInnerProductSpace

namespace EinsteinSmallDiameter
namespace Existence

local notation "V8" => EuclideanSpace ℝ (Fin 8)

/-- Two `1`-forms on `ℝ⁷` agreeing on the standard basis are equal. -/
theorem pcA_alt1_ext (a b : Alt 1) (h : ∀ k, a ![E7.e k] = b ![E7.e k]) : a = b := by
  have key : ∀ c : Alt 1, ∃ ℓ : E7 →L[ℝ] ℝ, ∀ w : E7,
      c ![w] = ℓ w ∧ c = ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1) ℓ := by
    intro c
    set ℓ : E7 →L[ℝ] ℝ := (ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1)).symm c with hℓ
    have hf : ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1) ℓ = c :=
      (ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1)).apply_symm_apply c
    refine ⟨ℓ, fun w => ⟨?_, hf.symm⟩⟩
    rw [← hf]
    simp [ContinuousAlternatingMap.ofSubsingleton_apply_apply]
  obtain ⟨la, hla⟩ := key a
  obtain ⟨lb, hlb⟩ := key b
  have : la = lb := by
    ext w
    conv_lhs => rw [E7.eq_sum_e w]
    conv_rhs => rw [E7.eq_sum_e w]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← (hla (E7.e k)).1, ← (hlb (E7.e k)).1, h k]
  rw [(hla 0).2, (hlb 0).2, this]

/-- Two `0`-forms with the same value are equal. -/
theorem pcA_alt0_ext (a b : Alt 0) (h : a ![] = b ![]) : a = b := by
  ext v
  rw [Subsingleton.allEq v ![]]; exact h

/-- The coordinates `Λ¹ × Λ⁰ ≃L ℝ⁸`, `(v, f) ↦ (v(e₀), …, v(e₆), f())`. -/
theorem pcA_coord : ∃ c : (Alt 1 × Alt 0) ≃L[ℝ] V8, ∀ (x : Alt 1 × Alt 0) (m : Fin 8),
    c x m = if h : m.val < 7 then x.1 ![E7.e ⟨m.val, h⟩] else x.2 ![] := by
  let fwd : (Alt 1 × Alt 0) →ₗ[ℝ] V8 :=
    { toFun := fun x => WithLp.toLp 2 (fun m : Fin 8 =>
        if h : m.val < 7 then x.1 ![E7.e ⟨m.val, h⟩] else x.2 ![])
      map_add' := by
        intro a b; ext m
        by_cases h : m.val < 7 <;> simp [h]
      map_smul' := by
        intro c a; ext m
        by_cases h : m.val < 7 <;> simp [h] }
  let inv : V8 →ₗ[ℝ] (Alt 1 × Alt 0) :=
    { toFun := fun y => (∑ k : Fin 7, y (Fin.castLE (by omega) k) •
          ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1) (E7.coord k),
          ContinuousAlternatingMap.constOfIsEmpty ℝ E7 (Fin 0) (y 7))
      map_add' := by
        intro a b
        ext1
        · simp [add_smul, Finset.sum_add_distrib]
        · ext v; simp
      map_smul' := by
        intro c a
        ext1
        · simp [Finset.smul_sum, smul_smul]
        · ext v; simp }
  let g : V8 ≃ₗ[ℝ] (Alt 1 × Alt 0) :=
    { toLinearMap := inv
      invFun := fwd
      left_inv := by
        intro y
        ext m
        simp only [fwd, inv, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases h : m.val < 7
        · simp [h]
        · have : m = 7 := by ext; simp; omega
          subst this
          simp
      right_inv := by
        intro x
        apply Prod.ext
        · apply pcA_alt1_ext
          intro k
          simp [fwd, inv]
        · apply pcA_alt0_ext
          simp [fwd, inv] }
  refine ⟨(g.toContinuousLinearEquiv).symm, ?_⟩
  intro x m
  rfl

/-! ### The ratio form `Z ↦ topRatio_w(ι_Z a ∧ b)` -/

/-- The identity `Λ^(3+4) → Λ⁷` (isolates the conversion `3 + 4 = 7`). -/
noncomputable def pcCast34 : Alt (3 + 4) →L[ℝ] Alt 7 := ContinuousLinearMap.id ℝ _

/-- The wedge of a `3`-form and a `4`-form as a `7`-form. -/
noncomputable def pcW (a : Alt 3) (b : Alt 4) : Alt 7 :=
  pcCast34 (ContinuousAlternatingMap.wedge a b)

theorem pcW_add_left (a a' : Alt 3) (b : Alt 4) : pcW (a + a') b = pcW a b + pcW a' b := by
  unfold pcW
  rw [ContinuousAlternatingMap.wedge_add_left, map_add]

theorem pcW_smul_left (c : ℝ) (a : Alt 3) (b : Alt 4) : pcW (c • a) b = c • pcW a b := by
  unfold pcW
  rw [ContinuousAlternatingMap.wedge_smul_left, map_smul]

theorem pcA_topRatio_add (w : Alt 3) (s t : Alt 7) :
    topRatio w (s + t) = topRatio w s + topRatio w t := by
  simp [topRatio, add_div]

theorem pcA_topRatio_smul (w : Alt 3) (c : ℝ) (t : Alt 7) :
    topRatio w (c • t) = c * topRatio w t := by
  simp [topRatio, mul_div_assoc]

/-- `a ↦ (Z ↦ ι_Z a)` as a continuous linear map. -/
noncomputable def pcCLL (k : ℕ) : Alt (k + 1) →L[ℝ] (E7 →L[ℝ] Alt k) :=
  (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E7) (F := ℝ) (n := k)).toContinuousLinearMap

/-- `Z ↦ topRatio_w((ι_Z a) ∧ b)`, `a, b ∈ Λ⁴`. -/
noncomputable def pcF (w : Alt 3) (a : Alt 4) (b : Alt 4) (Z : E7) : ℝ :=
  topRatio w (pcW (pcCLL 3 a Z) b)

theorem pcF_add (w : Alt 3) (a b : Alt 4) (Z Z' : E7) :
    pcF w a b (Z + Z') = pcF w a b Z + pcF w a b Z' := by
  have h1 : pcCLL 3 a (Z + Z') = pcCLL 3 a Z + pcCLL 3 a Z' := map_add _ _ _
  unfold pcF
  rw [h1, pcW_add_left]
  exact pcA_topRatio_add w _ _

theorem pcF_smul (w : Alt 3) (a b : Alt 4) (c : ℝ) (Z : E7) :
    pcF w a b (c • Z) = c * pcF w a b Z := by
  have h1 : pcCLL 3 a (c • Z) = c • pcCLL 3 a Z := map_smul _ _ _
  unfold pcF
  rw [h1, pcW_smul_left]
  exact pcA_topRatio_smul w c _

theorem pcW_raw_apply (a : Alt 3) (b : Alt 4) (v : Fin 7 → E7) :
    (ContinuousAlternatingMap.wedge a b : Alt 7) v = pcW a b v := rfl

theorem pcA_raw_ratio (w : Alt 3) (c : Alt 3) (e : Alt 4) :
    topRatio w (ContinuousAlternatingMap.wedge c e : Alt 7) = topRatio w (pcW c e) := by
  unfold topRatio
  rw [pcW_raw_apply]

theorem pcCLL_apply (k : ℕ) (a : Alt (k + 1)) (Z : E7) : pcCLL k a Z = a.curryLeft Z := rfl

/-- The raw ratio form is `pcF`. -/
theorem pcF_eq (w : Alt 3) (a b : Alt 4) (Z : E7) :
    topRatio w (ContinuousAlternatingMap.wedge (a.curryLeft Z) b : Alt 7) = pcF w a b Z := by
  rw [pcA_raw_ratio]
  simp only [pcF, pcCLL_apply]

/-- `pcF` is determined by its values on the standard basis. -/
theorem pcF_lin (w : Alt 3) (a b : Alt 4) (Z : E7) :
    pcF w a b Z = ∑ i, E7.coord i Z * pcF w a b (E7.e i) := by
  let T : E7 →ₗ[ℝ] ℝ :=
    { toFun := pcF w a b
      map_add' := fun x y => pcF_add w a b x y
      map_smul' := fun c x => by
        simp only [RingHom.id_apply, smul_eq_mul]
        exact pcF_smul w a b c x }
  have h : ∀ x, T x = pcF w a b x := fun x => rfl
  conv_lhs => rw [E7.eq_sum_e Z]
  rw [← h, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, h, smul_eq_mul]

end Existence
end EinsteinSmallDiameter
