import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighCtx

/-!
# Transitions of the bulkHigh model charts, part 1: the base coordinates

The base curve `abxCFt P W u 1` of the horizontal flow is `u · exp(W)` in the 2-step nilpotent group `H`
(left-invariant frame). Hence two flows compose by the Baker–Campbell–Hausdorff formula, which is EXACT here:
`cf(W', cf(W, u)) = cf(W + W' + bch(W, W'), u)` (`trh_cf_comp`), `bch` having only the fibre components
`y¹, y⁶` (E6 indices `0, 5`) and coefficient `m̃ = L_T/(2L₂L₃)`.

In model coordinates (E7 indices `1..6` = the horizontal part, coordinate `0` = circle), with scale `s`:
`trhStar P s a x = a + x + s • trhB P a x` is the group law `a ⋆ x` of `H` read in model coordinates
(`trh_E_star`), `trhB P a` the linear map `x ↦ bch(a, x)` (fibre valued, reads only the base coordinates `2..5`).
The transition between the chart at `v` (composed with a deck element `h` of sign class `ε`, base offset `δ₀`)
and the chart at `w` is, on the base, the AFFINE map
`trhAff P s ε δ₀ v w x = w + (−w) ⋆ (δ₀ ⋆ (ε · (v ⋆ (x − v))))` (`trh_aff_base`), with constant derivative `trhAffL`.
`TrhSign P h ε`: `h ∈ Π̂` maps `u · exp W` to `h(u) · exp(ε W)` and has orientation character the circle sign of `ε`.

-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

/-! ### BCH on `E6` -/

/-- The BCH correction `½[W, W']` of `H` in the coordinates of `abxCFt` (only `y¹`, `y⁶`, i.e. E6 indices `0, 5`). -/
noncomputable def trhBch (P : Params) (a b : E6) : E6 :=
  WithLp.toLp 2 ![Scales.mt P * (a 1 * b 2 - a 2 * b 1 + a 3 * b 4 - a 4 * b 3), 0, 0, 0, 0,
    Scales.mt P * (a 2 * b 3 - a 3 * b 2 + a 1 * b 4 - a 4 * b 1)]

/-- **Composition of horizontal base curves (exact BCH).** `u·exp(W)·exp(W') = u·exp(W + W' + bch(W, W'))`. -/
theorem trh_cf_comp (P : Params) (w w' u : E6) :
    abxCFt P w' (abxCFt P w u 1) 1 = abxCFt P (w + w' + trhBch P w w') u 1 := by
  have h2 := P.L2_pos.ne'
  have h3 := P.L3_pos.ne'
  have hT := P.LT_pos.ne'
  ext i
  fin_cases i <;> simp [abxCFt, trhBch, Scales.mt] <;> field_simp <;> ring

/-- `W ↦ cf(W, u, 1)` is injective (triangular in the coordinates). -/
theorem trh_cf_injective (P : Params) (u : E6) {w w' : E6} (h : abxCFt P w u 1 = abxCFt P w' u 1) : w = w' := by
  have h2 := P.L2_pos.ne'
  have h3 := P.L3_pos.ne'
  have hT := P.LT_pos.ne'
  have c : ∀ j : Fin 6, abxCFt P w u 1 j = abxCFt P w' u 1 j := fun j => by rw [h]
  have c0 := c 0
  have c1 := c 1
  have c2 := c 2
  have c3 := c 3
  have c4 := c 4
  have c5 := c 5
  simp [abxCFt] at c0 c1 c2 c3 c4 c5
  have e1 : w 1 = w' 1 := by field_simp at c1; linarith
  have e2 : w 2 = w' 2 := by field_simp at c2; linarith
  have e3 : w 3 = w' 3 := by field_simp at c3; linarith
  have e4 : w 4 = w' 4 := by field_simp at c4; linarith
  rw [e1, e2, e3, e4] at c0 c5
  have e0 : w 0 = w' 0 := by
    have : w 0 / P.LT = w' 0 / P.LT := by linarith
    field_simp at this; linarith
  have e5 : w 5 = w' 5 := by
    have : w 5 / P.LT = w' 5 / P.LT := by linarith
    field_simp at this; linarith
  ext j
  fin_cases j
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · exact e4
  · exact e5

/-- The inverse of `W ↦ cf(W, u, 1)`. -/
noncomputable def trhCfInv (P : Params) (u z : E6) : E6 :=
  WithLp.toLp 2 ![
    P.LT * (z 0 - u 0 - (P.L3 * (z 2 - u 2) / P.L3) * (u 1 + P.L2 * (z 1 - u 1) / (2 * P.L2)) -
      (P.L3 * (z 4 - u 4) / P.L3) * (u 3 + P.L2 * (z 3 - u 3) / (2 * P.L2))),
    P.L2 * (z 1 - u 1), P.L3 * (z 2 - u 2), P.L2 * (z 3 - u 3), P.L3 * (z 4 - u 4),
    P.LT * (z 5 - u 5 - (P.L2 * (z 3 - u 3) / P.L2) * (u 2 + P.L3 * (z 2 - u 2) / (2 * P.L3)) -
      (P.L3 * (z 4 - u 4) / P.L3) * (u 1 + P.L2 * (z 1 - u 1) / (2 * P.L2)))]

/-- `cf(trhCfInv u z, u, 1) = z`. -/
theorem trh_cf_inv (P : Params) (u z : E6) : abxCFt P (trhCfInv P u z) u 1 = z := by
  have h2 := P.L2_pos.ne'
  have h3 := P.L3_pos.ne'
  have hT := P.LT_pos.ne'
  ext i
  fin_cases i <;> simp [abxCFt, trhCfInv] <;> field_simp <;> ring

/-! ### Model coordinates -/

/-- The linear map `x ↦ bch(a_H, x_H)` in model coordinates (values in the fibre coordinates `1, 6` of `E7`;
it reads only the base coordinates `2..5` of `a` and `x`). -/
noncomputable def trhB (P : Params) (a : E7) : E7 →L[ℝ] E7 :=
  (Scales.mt P • (E7.coord 2 a • E7.coord 3 - E7.coord 3 a • E7.coord 2 + E7.coord 4 a • E7.coord 5 -
      E7.coord 5 a • E7.coord 4)).smulRight (E7.e 1) +
  (Scales.mt P • (E7.coord 3 a • E7.coord 4 - E7.coord 4 a • E7.coord 3 + E7.coord 2 a • E7.coord 5 -
      E7.coord 5 a • E7.coord 2)).smulRight (E7.e 6)

/-- Coordinates of `trhB`. -/
theorem trh_B_coord (P : Params) (a x : E7) (i : Fin 7) :
    E7.coord i (trhB P a x) =
      (if i = 1 then Scales.mt P * (E7.coord 2 a * E7.coord 3 x - E7.coord 3 a * E7.coord 2 x +
        E7.coord 4 a * E7.coord 5 x - E7.coord 5 a * E7.coord 4 x) else 0) +
      (if i = 6 then Scales.mt P * (E7.coord 3 a * E7.coord 4 x - E7.coord 4 a * E7.coord 3 x +
        E7.coord 2 a * E7.coord 5 x - E7.coord 5 a * E7.coord 2 x) else 0) := by
  simp only [trhB, ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply, E7.coord_add,
    E7.coord_smul, E7.coord_e, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.add_apply, smul_eq_mul]
  split_ifs <;> simp_all <;> ring

/-- **The group law of `H` in model coordinates at scale `s`**: `a ⋆ x = a + x + s·bch(a, x)`. -/
noncomputable def trhStar (P : Params) (s : ℝ) (a x : E7) : E7 := a + x + s • trhB P a x

theorem trh_v16_coord (x : E7) (j : Fin 6) : v16 x j = E7.coord j.succ x := rfl

/-- `s·(a ⋆ x)_H = s a_H + s x_H + bch(s a_H, s x_H)`. -/
theorem trh_v16_star (P : Params) (s : ℝ) (a x : E7) :
    s • v16 (trhStar P s a x) = s • v16 a + s • v16 x + trhBch P (s • v16 a) (s • v16 x) := by
  ext j
  fin_cases j <;>
    simp [trhStar, trh_v16_coord, trh_B_coord, trhBch, Fin.succ] <;> ring

/-- **Base curves in model coordinates**: `E(a)·exp(s x) = E(a ⋆ x)` with `E(z) = cf(s z_H, u, 1) = u·exp(s z_H)`. -/
theorem trh_E_star (P : Params) (s : ℝ) (u : E6) (a x : E7) :
    abxCFt P (s • v16 x) (abxCFt P (s • v16 a) u 1) 1 = abxCFt P (s • v16 (trhStar P s a x)) u 1 := by
  rw [trh_cf_comp, trh_v16_star]

/-- `w ⋆ ((−w) ⋆ z) = z` (inverse in the group law). -/
theorem trh_star_inv (P : Params) (s : ℝ) (w z : E7) : trhStar P s w (trhStar P s (-w) z) = z := by
  ext i
  fin_cases i <;> simp [trhStar, trh_B_coord] <;> ring

/-- `0 ⋆ x = x`. -/
theorem trh_star_zero (P : Params) (s : ℝ) (x : E7) : trhStar P s 0 x = x := by
  ext i
  fin_cases i <;> simp [trhStar, trh_B_coord]

/-- The circle coordinate is additive: `(a ⋆ x)⁰ = a⁰ + x⁰`. -/
theorem trh_star_coord0 (P : Params) (s : ℝ) (a x : E7) :
    E7.coord 0 (trhStar P s a x) = E7.coord 0 a + E7.coord 0 x := by
  simp [trhStar, trh_B_coord]

/-! ### The affine transition -/

/-- **The base transition** from the chart at `v` (composed with a deck element of sign class `ε` and base offset
`δ₀`) to the chart at `w`: `x ↦ w + (−w) ⋆ (δ₀ ⋆ (ε (v ⋆ (x − v))))`. -/
noncomputable def trhAff (P : Params) (s : ℝ) (ε : Fin 7 → Bool) (δ₀ v w : E7) (x : E7) : E7 :=
  trhStar P s (-w) (trhStar P s δ₀ (signIso ε (trhStar P s v (x - v)))) + w

/-- The (constant) derivative of `trhAff`. -/
noncomputable def trhAffL (P : Params) (s : ℝ) (ε : Fin 7 → Bool) (δ₀ v w : E7) : E7 →L[ℝ] E7 :=
  (ContinuousLinearMap.id ℝ E7 + s • trhB P (-w)) ∘L (ContinuousLinearMap.id ℝ E7 + s • trhB P δ₀) ∘L
    (signIso ε).toContinuousLinearEquiv.toContinuousLinearMap ∘L (ContinuousLinearMap.id ℝ E7 + s • trhB P v)

theorem trh_star_hasFDerivAt (P : Params) (s : ℝ) (a x : E7) :
    HasFDerivAt (trhStar P s a) (ContinuousLinearMap.id ℝ E7 + s • trhB P a) x := by
  have h1 : HasFDerivAt (fun y : E7 => a + y) (ContinuousLinearMap.id ℝ E7) x :=
    (hasFDerivAt_id x).const_add a
  have h2 : HasFDerivAt (fun y : E7 => s • trhB P a y) (s • trhB P a) x :=
    (trhB P a).hasFDerivAt.const_smul s
  exact h1.add h2

/-- `trhAff` has derivative `trhAffL` everywhere. -/
theorem trh_aff_hasFDerivAt (P : Params) (s : ℝ) (ε : Fin 7 → Bool) (δ₀ v w x : E7) :
    HasFDerivAt (trhAff P s ε δ₀ v w) (trhAffL P s ε δ₀ v w) x := by
  have hv : HasFDerivAt (fun y : E7 => trhStar P s v (y - v)) (ContinuousLinearMap.id ℝ E7 + s • trhB P v) x := by
    have := (trh_star_hasFDerivAt P s v (x - v)).comp x ((hasFDerivAt_id x).sub_const v)
    exact this.congr_fderiv (ContinuousLinearMap.comp_id _)
  have hσ := ((signIso ε).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x := trhStar P s v (x - v))).comp x hv
  have hδ := (trh_star_hasFDerivAt P s δ₀ _).comp x hσ
  have hw := (trh_star_hasFDerivAt P s (-w) _).comp x hδ
  have := hw.add_const w
  unfold trhAff trhAffL
  exact this

theorem trh_aff_fderiv (P : Params) (s : ℝ) (ε : Fin 7 → Bool) (δ₀ v w x : E7) :
    fderiv ℝ (trhAff P s ε δ₀ v w) x = trhAffL P s ε δ₀ v w :=
  (trh_aff_hasFDerivAt P s ε δ₀ v w x).fderiv

theorem trh_aff_contDiff (P : Params) (s : ℝ) (ε : Fin 7 → Bool) (δ₀ v w : E7) {n : WithTop ℕ∞} :
    ContDiff ℝ n (trhAff P s ε δ₀ v w) := by
  have hst : ∀ a : E7, ContDiff ℝ n (trhStar P s a) := fun a => by
    unfold trhStar
    exact (contDiff_const.add contDiff_id).add ((trhB P a).contDiff.const_smul s)
  unfold trhAff
  exact ((hst (-w)).comp ((hst δ₀).comp ((signIso ε).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
    ((hst v).comp (contDiff_id.sub contDiff_const))))).add contDiff_const

/-- Circle coordinate of `trhAff`: `(trhAff x)⁰ = ε₀ x⁰ + δ₀⁰`. -/
theorem trh_aff_coord0 (P : Params) (s : ℝ) (ε : Fin 7 → Bool) (δ₀ v w x : E7) :
    E7.coord 0 (trhAff P s ε δ₀ v w x) = GroupAux.sgn ε 0 * E7.coord 0 x + E7.coord 0 δ₀ := by
  simp only [trhAff, E7.coord_add, trh_star_coord0, GroupAux.coord_signIso, map_neg, map_sub]
  ring

/-- Circle coordinate of `trhAffL`: `(trhAffL ξ)⁰ = ε₀ ξ⁰`. -/
theorem trh_affL_coord0 (P : Params) (s : ℝ) (ε : Fin 7 → Bool) (δ₀ v w ξ : E7) :
    E7.coord 0 (trhAffL P s ε δ₀ v w ξ) = GroupAux.sgn ε 0 * E7.coord 0 ξ := by
  simp [trhAffL, trh_B_coord, GroupAux.coord_signIso]

/-- Explicit form: `trhAff x = ε x + δ₀ + s (ε bch(v, x) + bch(δ₀, ε x) − bch(w, δ₀) − bch(w, ε x))`. -/
theorem trh_aff_eq (P : Params) (s : ℝ) (ε : Fin 7 → Bool) (δ₀ v w x : E7) :
    trhAff P s ε δ₀ v w x = signIso ε x + δ₀ + s • (signIso ε (trhB P v x) + trhB P δ₀ (signIso ε x) -
      trhB P w δ₀ - trhB P w (signIso ε x)) := by
  ext i
  fin_cases i <;> simp [trhAff, trhStar, trh_B_coord, GroupAux.coord_signIso, GroupAux.sgn] <;>
    split_ifs <;> ring

/-! ### Deck elements on the base -/

/-- The sign action of `ε` on the coframe coordinates `E6` (`= v16 ∘ signIso ε` on the horizontal part). -/
noncomputable def trhSgn6 (ε : Fin 7 → Bool) (W : E6) : E6 := WithLp.toLp 2 (fun j => GroupAux.sgn ε j.succ * W j)

theorem trh_v16_signIso (ε : Fin 7 → Bool) (x : E7) : v16 (signIso ε x) = trhSgn6 ε (v16 x) := by
  ext j
  simp [trhSgn6, trh_v16_coord, GroupAux.coord_signIso]

/-- **Sign class of a deck element**: `h(u · exp W) = h(u) · exp(ε W)` on the base, and the orientation character
`w(h)` is the circle sign `ε₀` (for `h = L_γ ∘ Q_k`, `ε = sgnV k`; proved in `AtlasModelsTransHiGroup`). -/
def TrhSign (P : Params) (h : Pihat) (ε : Fin 7 → Bool) : Prop :=
  (∀ W u : E6, toE6 ((h.1 : Equiv.Perm H) (toE6.symm (abxCFt P W u 1))) =
    abxCFt P (trhSgn6 ε W) (toE6 ((h.1 : Equiv.Perm H) (toE6.symm u))) 1) ∧
  (((wPihat h : ℤˣ) : ℤ) : ℝ) = GroupAux.sgn ε 0

/-- The base offset `δ₀` of the deck element `h` at `u₀` and scale `s` (model coordinates, circle part `0`):
`u₀ · exp(s δ₀) = h(u₀)`. -/
noncomputable def trhDelta (P : Params) (s : ℝ) (h : Pihat) (u₀ : E6) : E7 :=
  E7.ofFun (Fin.cons 0 (fun j : Fin 6 => s⁻¹ * trhCfInv P u₀ (toE6 ((h.1 : Equiv.Perm H) (toE6.symm u₀))) j))

theorem trh_delta_coord0 (P : Params) (s : ℝ) (h : Pihat) (u₀ : E6) : E7.coord 0 (trhDelta P s h u₀) = 0 := rfl

theorem trh_delta_cf (P : Params) {s : ℝ} (hs : s ≠ 0) (h : Pihat) (u₀ : E6) :
    abxCFt P (s • v16 (trhDelta P s h u₀)) u₀ 1 = toE6 ((h.1 : Equiv.Perm H) (toE6.symm u₀)) := by
  have : s • v16 (trhDelta P s h u₀) = trhCfInv P u₀ (toE6 ((h.1 : Equiv.Perm H) (toE6.symm u₀))) := by
    ext j
    simp only [PiLp.smul_apply, smul_eq_mul, trh_v16_coord, trhDelta, E7.coord_ofFun, Fin.cons_succ]
    field_simp
  rw [this, trh_cf_inv]

/-- **`h` in model coordinates**: `h(E(z)) = E(δ₀ ⋆ ε z)`. -/
theorem trh_deck_E (P : Params) {s : ℝ} (hs : s ≠ 0) (h : Pihat) (ε : Fin 7 → Bool) (hh : TrhSign P h ε)
    (u₀ : E6) (z : E7) :
    toE6 ((h.1 : Equiv.Perm H) (toE6.symm (abxCFt P (s • v16 z) u₀ 1))) =
      abxCFt P (s • v16 (trhStar P s (trhDelta P s h u₀) (signIso ε z))) u₀ 1 := by
  have e : trhSgn6 ε (s • v16 z) = s • v16 (signIso ε z) := by
    ext j
    simp [trhSgn6, trh_v16_coord, GroupAux.coord_signIso]
    ring
  rw [hh.1, ← trh_delta_cf P hs h u₀, e, trh_E_star]

/-- **Base identity of the transition (pure algebra).** If `h(E(z)) = E(δ₀ ⋆ ε z)` for all `z`, then for every `x`
the base point of the chart at `w` at the offset `trhAff x − w` is `h` of the base point of the chart at `v` at the
offset `x − v`: `E(w) · exp(s (trhAff x − w)) = h(E(v) · exp(s (x − v)))`. -/
theorem trh_aff_base (P : Params) (s : ℝ) (hH : H → H) (ε : Fin 7 → Bool) (δ₀ : E7) (u₀ : E6)
    (hdeck : ∀ z : E7, toE6 (hH (toE6.symm (abxCFt P (s • v16 z) u₀ 1))) =
      abxCFt P (s • v16 (trhStar P s δ₀ (signIso ε z))) u₀ 1) (v w x : E7) :
    abxCFt P (s • v16 (trhAff P s ε δ₀ v w x - w)) (abxCFt P (s • v16 w) u₀ 1) 1 =
      toE6 (hH (toE6.symm (abxCFt P (s • v16 (x - v)) (abxCFt P (s • v16 v) u₀ 1) 1))) := by
  rw [trh_E_star, trh_E_star, hdeck, trhAff, add_sub_cancel_right, trh_star_inv]

/-- The identity has sign class `0` (all `false`) and offset `0`: `TrhSign P 1 (fun _ => false)`. -/
theorem trh_sign_one (P : Params) : TrhSign P 1 (fun _ => false) := by
  refine ⟨fun W u => ?_, ?_⟩
  · have : trhSgn6 (fun _ => false) W = W := by ext j; simp [trhSgn6, GroupAux.sgn]
    simp [this]
  · simp [GroupAux.sgn]

end Approx
end EinsteinSmallDiameter
