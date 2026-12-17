import EinsteinSmallDiameter.Approx.AtlasModelsTransArr
import EinsteinSmallDiameter.Approx.AtlasModelsTransHiCorAuxK2d
import EinsteinSmallDiameter.Approx.AtlasModelsTransHiBoundsAux1

/-!
# K2 of the array transitions (`arr_coinc'`): algebra helpers

Base-aware bound of `trhB`, the projection of the unsquashed array chart in `arrPt` coordinates, injectivity of `arrPt`
(off the circle), the base identity at a coincidence, the circle coordinate of `traAff`, freeness of the circle action
for `traPhi`, and a constant shift of jets.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models BulkTorsion

theorem k2r_v16_add (a b : E7) : v16 (a + b) = v16 a + v16 b := by
  ext j
  simp [trh_v16_coord]

theorem k2r_v16_neg (a : E7) : v16 (-a) = - v16 a := by
  ext j
  simp [trh_v16_coord]

/-- `trhB` reads only the base coordinates `2..5` of `a`. -/
theorem k2r_B_base (P : Params) (a : E7) (M : ℝ) (hM : ∀ i : Fin 4, |E7.coord (bIdx i) a| ≤ M) (x : E7) :
    ‖trhB P a x‖ ≤ 8 * Scales.mt P * M * ‖x‖ := by
  set ah : E7 := E7.ofFun ![0, 0, E7.coord 2 a, E7.coord 3 a, E7.coord 4 a, E7.coord 5 a, 0] with hah
  have hB : trhB P a x = trhB P ah x := by
    ext i
    simp [trh_B_coord, hah, E7.coord_ofFun]
  have m2 := hM 0
  have m3 := hM 1
  have m4 := hM 2
  have m5 := hM 3
  simp only [bIdx] at m2 m3 m4 m5
  simp at m2 m3 m4 m5
  have hM0 : 0 ≤ M := (abs_nonneg _).trans m2
  have hn : ‖ah‖ ≤ 2 * M := by
    have h2 : ‖ah‖ ^ 2 ≤ (2 * M) ^ 2 := by
      rw [E7.norm_sq_eq, Fin.sum_univ_seven]
      simp only [hah, E7.coord_ofFun]
      simp
      have q2 := sq_le_sq' (abs_le.1 m2).1 (abs_le.1 m2).2
      have q3 := sq_le_sq' (abs_le.1 m3).1 (abs_le.1 m3).2
      have q4 := sq_le_sq' (abs_le.1 m4).1 (abs_le.1 m4).2
      have q5 := sq_le_sq' (abs_le.1 m5).1 (abs_le.1 m5).2
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h2
  rw [hB]
  refine (trhX_B_norm P ah x).trans ?_
  have hm := k2_mt_nonneg P
  calc 4 * Scales.mt P * ‖ah‖ * ‖x‖ ≤ 4 * Scales.mt P * (2 * M) * ‖x‖ := by gcongr
    _ = 8 * Scales.mt P * M * ‖x‖ := by ring


/-- The base point of the unsquashed array chart, in `arrPt` coordinates:
`π(Φ_v y) = arrPt((ξ + v) ⋆ y − ξ)`. -/
theorem k2r_proj (I : ConstructionInput) (h23 : I.P.L2 = I.P.L3) (p₀ : BulkCover I.D) (fr : ArrFrame) {s : ℝ}
    (hs : s ≠ 0) (v y : E7) (hlift : bulkProj I.D (arrCentre I p₀ fr s v) = arrPt I.P fr s v)
    (hdom : ((1 : ℝ), arrCentre I p₀ fr s v) ∈ TauCeti.flowDomain (hVec I (s • v16 (afVec fr.F y)))) :
    bulkProj I.D (traPhi I p₀ fr s v y) =
      arrPt I.P fr s (trhStar I.P s (arrXi fr s + v) y - arrXi fr s) := by
  have h1 := tra_base_cf I h23 p₀ fr hs v y hlift hdom
  rw [trh_E_star] at h1
  rw [tra_arrPt_cf I.P fr hs, add_sub_cancel]
  have h2 : (Nil.Phi fr.F)⁻¹ (bulkProj I.D (traPhi I p₀ fr s v y)) =
      toE6.symm (abxCFt I.P (s • v16 (trhStar I.P s (arrXi fr s + v) y)) (toE6 fr.o) 1) := by
    apply toE6.injective
    rw [h1, Equiv.apply_symm_apply]
  rw [← h2]
  simp

/-- `arrPt` is injective off the circle: equal points have equal horizontal parts. -/
theorem k2r_arrPt_inj (P : Params) (fr : ArrFrame) {s : ℝ} (hs : s ≠ 0) {a b : E7}
    (h : arrPt P fr s a = arrPt P fr s b) : v16 a = v16 b := by
  rw [tra_arrPt_cf P fr hs, tra_arrPt_cf P fr hs] at h
  have h1 := toE6.symm.injective ((Nil.Phi fr.F).injective h)
  have h2 := trh_cf_injective P _ h1
  have h3 : v16 (arrXi fr s + a) = v16 (arrXi fr s + b) :=
    smul_right_injective E6 hs h2
  rw [k2r_v16_add, k2r_v16_add] at h3
  exact add_left_cancel h3

theorem k2r_star_v16 (P : Params) {s : ℝ} (hs : s ≠ 0) (a : E7) {x y : E7} (h : v16 x = v16 y) :
    v16 (trhStar P s a x) = v16 (trhStar P s a y) := by
  have e1 := trh_v16_star P s a x
  have e2 := trh_v16_star P s a y
  rw [h] at e1
  exact smul_right_injective E6 hs (e1.trans e2.symm)

theorem k2r_coord_xi0 (fr : ArrFrame) (s : ℝ) : E7.coord 0 (arrXi fr s) = 0 := by
  simp [arrXi, E7.coord_ofFun]

/-- **Base identity at a coincidence.** If `h` induces `g` and carries the window point of `(v, p)` to that of `(w, q)`,
then `traAff p = q` off the circle coordinate. -/
theorem k2r_off (P : Params) (fr : ArrFrame) {s : ℝ} (hs : s ≠ 0) (h : Equiv.Perm H) (g : AllowedMap)
    (hh : ∀ u : E7, h (arrPt P fr s u) = arrPt P fr s (g.toFun u)) (κ : ℝ) (v w p q : E7)
    (hrel : arrPt P fr s (trhStar P s (arrXi fr s + w) (q - w) - arrXi fr s) =
      h (arrPt P fr s (trhStar P s (arrXi fr s + v) (p - v) - arrXi fr s))) :
    ∀ i : Fin 7, i ≠ 0 → E7.coord i (traAff P s (arrXi fr s) g κ v w p) = E7.coord i q := by
  set ξ := arrXi fr s with hξ
  set z := trhStar P s (ξ + v) (p - v) - ξ with hz
  rw [hh] at hrel
  have h1 := k2r_arrPt_inj P fr hs hrel
  -- `ξ + z' = a ⋆ (q - w)` with `a = ξ + w`
  have h2 : v16 (trhStar P s (ξ + w) (q - w)) = v16 (ξ + g.toFun z) := by
    have : v16 (trhStar P s (ξ + w) (q - w) - ξ) = v16 (g.toFun z) := h1
    rw [sub_eq_add_neg, k2r_v16_add, k2r_v16_neg] at this
    rw [k2r_v16_add]
    have := congrArg (fun t => v16 ξ + t) this
    simpa using this
  have h3 := k2r_star_v16 P hs (-(ξ + w)) h2
  rw [show -(ξ + w) = -(ξ + w) from rfl] at h3
  have h4 : trhStar P s (-(ξ + w)) (trhStar P s (ξ + w) (q - w)) = q - w := by
    have := trh_star_inv P s (-(ξ + w)) (q - w)
    rwa [neg_neg] at this
  rw [h4] at h3
  intro i hi
  have hj : i = (i.pred hi).succ := (Fin.succ_pred i hi).symm
  have h5 := congrArg (fun t : E6 => t (i.pred hi)) h3
  simp only [trh_v16_coord, ← hj, map_sub] at h5
  have h6 : E7.coord i (traAff P s ξ g κ v w p) =
      E7.coord i (trhStar P s (-(ξ + w)) (ξ + g.toFun z)) + E7.coord i w := by
    simp [traAff, hz, E7.coord_e, hi]
  rw [h6, ← h5]
  ring

/-- The circle coordinate of `traAff` at `p`: `(g p)⁰ + κ`. -/
theorem k2r_circ (P : Params) (fr : ArrFrame) (s : ℝ) (g : AllowedMap) (ε : Fin 7 → Bool) (hg : g.A = signIso ε)
    (κ : ℝ) (v w p : E7) :
    E7.coord 0 (traAff P s (arrXi fr s) g κ v w p) = E7.coord 0 (g.toFun p) + κ := by
  have hx := k2r_coord_xi0 fr s
  simp only [traAff, E7.coord_add, E7.coord_smul, E7.coord_e, trh_star_coord0, map_neg, map_sub, hx,
    AllowedMap.toFun, hg, GroupAux.coord_signIso]
  simp

/-- Freeness of the circle action for `traPhi`. -/
theorem k2r_tau_p (I : ConstructionInput) (p₀ : BulkCover I.D) (fr : ArrFrame) {s : ℝ} (hs : 0 < s) (v w τp q : E7)
    (hoff : ∀ i : Fin 7, i ≠ 0 → E7.coord i τp = E7.coord i q)
    (heq : traPhi I p₀ fr s v (τp - w) = traPhi I p₀ fr s v (q - w))
    (hb : |E7.coord 0 τp - E7.coord 0 q| ≤ Real.pi * I.P.gs / s) : τp = q := by
  have hv : v16 (τp - w) = v16 (q - w) := by
    ext j
    simp only [trh_v16_coord, map_sub]
    by_cases h0 : j.succ = 0
    · exact absurd h0 (Fin.succ_ne_zero j)
    · rw [hoff _ h0]
  have key := k2_tau_p I (arrCentre I p₀ fr s v) hs 0 (afVec fr.F (τp - w)) (afVec fr.F (q - w))
    (fun i hi => by
      have e : ∀ y : E7, E7.coord i (afVec fr.F y) = v16 (afVec fr.F y) (i.pred hi) := fun y => by
        simp [trh_v16_coord, Fin.succ_pred]
      rw [e, e, tra_v16_afVec, tra_v16_afVec, hv])
    (by simpa [traPhi] using heq)
    (by rw [tra_afVec_coord0, tra_afVec_coord0]; simpa [map_sub] using hb)
  have hn : afVec fr.F (τp - w) = afVec fr.F (q - w) := by simpa using key
  have : ‖(τp - w) - (q - w)‖ = 0 := by
    have e : afVec fr.F ((τp - w) - (q - w)) = afVec fr.F (τp - w) - afVec fr.F (q - w) := by
      rw [sub_eq_add_neg, tra_afVec_add, show -(q - w) = (-1 : ℝ) • (q - w) by simp, tra_afVec_smul]
      simp [sub_eq_add_neg]
    rw [← tra_afVec_norm fr.F, e, hn, sub_self, norm_zero]
  have h0 : (τp - w) - (q - w) = 0 := norm_eq_zero.1 this
  have : τp - q = 0 := by simpa using h0
  exact sub_eq_zero.1 this

/-- A constant shift does not change the jets of order `≥ 1`. -/
theorem k2r_shift_jets (U : Set E7) (hUo : IsOpen U) (f : E7 → E7) (hf : ContDiffOn ℝ 2 f U) (c : E7) (B : ℝ)
    (hb : ∀ i ≤ 2, ∀ x ∈ U, ‖iteratedFDeriv ℝ i f x‖ ≤ B) :
    ∀ i ≤ 2, ∀ x ∈ U, ‖iteratedFDeriv ℝ i (fun y => f y + c) x‖ ≤ B + ‖c‖ := by
  intro i hi x hx
  have hfx : ContDiffAt ℝ 2 f x := hf.contDiffAt (hUo.mem_nhds hx)
  have hfun : (fun y => f y + c) = f + fun _ => c := rfl
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · rw [norm_iteratedFDeriv_zero]
    have := hb 0 (by norm_num) x hx
    rw [norm_iteratedFDeriv_zero] at this
    exact (norm_add_le _ _).trans (by linarith)
  · rw [hfun, iteratedFDeriv_add_apply (hfx.of_le (by exact_mod_cast hi)) contDiffAt_const,
      iteratedFDeriv_const_of_ne (by omega)]
    have := hb i hi x hx
    simpa using this.trans (by linarith [norm_nonneg c])

end Approx
end EinsteinSmallDiameter
