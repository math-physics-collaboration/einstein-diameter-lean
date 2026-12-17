import EinsteinSmallDiameter.Approx.AtlasModelsTransHiCorAuxK2c

/-!
# K2 (`trh_coinc_gen`): the proof

`k2_main` is the statement of `trh_coinc_gen`. Route: coincidence gives `h ∈ Π̂` (`bulkMap_eq_iff`), D1 gives its sign class,
the base identity gives `trhAff p = q` off the circle coordinate, `mdl_transition_t` (circle offset `t = q⁰ − (trhAff p)⁰`)
gives `τ`; `τ p = q` by freeness of the circle action; `g = (signIso ε, q − ε p)` is induced by D2.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models BulkTorsion

variable {Is : ℕ → ConstructionInput}

/-- Base identity at a coincidence: from `Φ_w(q − w) = h • Φ_v(p − v)`, the transition `trhAff` maps `p` to `q` off the
circle coordinate. -/
theorem k2_base (I : ConstructionInput) (p₀ : BulkCover I.D) {s : ℝ} (m : FlatModel) {R : ℝ}
    (hm : TrhModel I.P (bulkProj I.D p₀) s m R) (hsc : TrhScale I s R) {v w : E7} (hv : v ∈ m.Adm R)
    (hw : w ∈ m.Adm R) (h : Pihat) (ε : Fin 7 → Bool) (hh : TrhSign I.P h ε) {p q : E7}
    (hp : p - v ∈ ball (0 : E7) (m.rad v)) (hq : q - w ∈ ball (0 : E7) (m.rad w))
    (hid : bulkChartUp I (mdlCentre I p₀ s w) s (q - w) = h • bulkChartUp I (mdlCentre I p₀ s v) s (p - v)) :
    ∀ i : Fin 7, i ≠ 0 → E7.coord i q =
      E7.coord i (trhAff I.P s ε (trhDelta I.P s h (toE6 (bulkProj I.D p₀))) v w p) := by
  have hs : 0 < s := hsc.pos
  have hproj_smul : ∀ z : BulkCover I.D, bulkProj I.D (h • z) = (h.1 : Equiv.Perm H) (bulkProj I.D z) := by
    intro z
    show ((I.D.proj (I.D.lift h z.1) : HcircOpens) : H) = _
    rw [I.D.proj_lift]
    rfl
  set u₀ : E6 := toE6 (bulkProj I.D p₀) with hu₀
  set δ₁ := trhDelta I.P s h u₀ with hδ₁
  have e1 := trh_geo_base hm hsc hw (q - w) hq
  have e2 := trh_geo_base hm hsc hv (p - v) hp
  have e3 := trh_aff_base I.P s (h.1 : Equiv.Perm H) ε δ₁ u₀ (trh_deck_E I.P hs.ne' h ε hh u₀) v w p
  have hpr : toE6 (bulkProj I.D (bulkChartUp I (mdlCentre I p₀ s w) s (q - w))) =
      toE6 ((h.1 : Equiv.Perm H) (bulkProj I.D (bulkChartUp I (mdlCentre I p₀ s v) s (p - v)))) := by
    rw [hid, hproj_smul]
  rw [e1] at hpr
  rw [← e2, Equiv.symm_apply_apply] at e3
  have hcf : abxCFt I.P (s • v16 (q - w)) (abxCFt I.P (s • v16 w) u₀ 1) 1 =
      abxCFt I.P (s • v16 (trhAff I.P s ε δ₁ v w p - w)) (abxCFt I.P (s • v16 w) u₀ 1) 1 := by
    rw [hpr, e3]
  have hinj := trh_cf_injective I.P _ hcf
  intro i hi
  have hj : i = (i.pred hi).succ := (Fin.succ_pred i hi).symm
  have := congrArg (fun z : E6 => z (i.pred hi)) hinj
  simp only [PiLp.smul_apply, smul_eq_mul, trh_v16_coord, ← hj, map_sub] at this
  have := mul_left_cancel₀ hs.ne' this
  linarith

/-- Freeness of the circle action: two points of a chart with the same image and the same horizontal part, whose circle
coordinates differ by at most `π g_s/s`, coincide. -/
theorem k2_tau_p (I : ConstructionInput) (c : BulkCover I.D) {s : ℝ} (hs : 0 < s) (w τp q : E7)
    (hoff : ∀ i : Fin 7, i ≠ 0 → E7.coord i τp = E7.coord i q)
    (heq : bulkChartUp I c s (τp - w) = bulkChartUp I c s (q - w))
    (hb : |E7.coord 0 τp - E7.coord 0 q| ≤ Real.pi * I.P.gs / s) : τp = q := by
  have hgs := I.P.gs_pos
  set u : ℝ := E7.coord 0 τp - E7.coord 0 q with hu
  have hτ : τp - w = (q - w) + u • E7.e 0 := by
    ext i
    by_cases hi : i = 0
    · subst hi; simp [hu]
    · simp [hi, hoff i hi]
  rw [hτ, trh_chartUp_rot] at heq
  have h0 : bulkChartUp I c s (q - w) = rotB I 0 (bulkChartUp I c s (q - w)) := (Subtype.ext (I.D.rot_zero _)).symm
  obtain ⟨n, hn⟩ := bsa_valid_exp I (p := bulkChartUp I c s (q - w)) (q := bulkChartUp I c s (q - w))
    (t := s * u / I.P.gs) (t' := 0) heq.symm h0
  have habs : |s * u / I.P.gs| ≤ Real.pi := by
    rw [abs_div, abs_mul, abs_of_pos hs, abs_of_pos hgs, div_le_iff₀ hgs]
    have := mul_le_mul_of_nonneg_left hb hs.le
    calc s * |u| ≤ s * (Real.pi * I.P.gs / s) := this
      _ = Real.pi * I.P.gs := by field_simp
  have hpi := Real.pi_pos
  have hn0 : n = 0 := by
    rw [zero_add] at hn
    rw [hn] at habs
    have h1 : |(n : ℝ)| * (2 * Real.pi) ≤ Real.pi := by
      rwa [abs_mul, abs_of_pos (show 0 < 2 * Real.pi by positivity)] at habs
    have h2 : |(n : ℝ)| < 1 := by nlinarith
    have h3 : |n| < 1 := by exact_mod_cast h2
    have := abs_lt.1 h3
    omega
  subst hn0
  have : s * u / I.P.gs = 0 := by simpa using hn
  have hu0 : u = 0 := by
    rcases div_eq_zero_iff.1 this with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h hs.ne'
      · exact h
    · exact absurd h hgs.ne'
  ext i
  by_cases hi : i = 0
  · subst hi; linarith
  · exact hoff i hi

/-- The map `x ↦ ε x + (q − ε p)` is induced by `Π̂` (class `k`, lattice vector `γ` of D1) when `trhAff p = q` off the circle. -/
theorem k2_induced (P : Params) (y₀ : H) {s : ℝ} (hs : 0 < s) (h : Pihat) (kk : Fin 8) (γ : Fin 4 → ℤ)
    (hγ0 : Even (γ 0 - γ 2)) (hγ1 : Even (γ 1 - γ 3))
    (hbase : ∀ (y : H) (i : Fin 4), hY ((h.1 : Equiv.Perm H) y) (bIdx i) =
        sgnR kk (bIdx i) * hY y (bIdx i) + (2 * γ i + sK kk i)) (v w p q : E7)
    (hoff : ∀ i : Fin 7, i ≠ 0 → E7.coord i q =
      E7.coord i (trhAff P s (sgnV kk) (trhDelta P s h (toE6 y₀)) v w p)) :
    ∃ g ∈ inducedMaps P y₀ s, g.A = signIso (sgnV kk) ∧ g.b = q - signIso (sgnV kk) p := by
  refine FieldsAux.mk_induced P y₀ s kk γ hγ0 hγ1 _ (fun i => ?_)
  have hi : bIdx i ≠ 0 := by fin_cases i <;> simp [bIdx]
  have h1 : bIdx i ≠ 1 := by fin_cases i <;> simp [bIdx]
  have h6 : bIdx i ≠ 6 := by fin_cases i <;> simp [bIdx]
  rw [← trh_delta_base P hs h y₀ kk γ hbase i, map_sub, hoff _ hi, trh_aff_eq]
  simp only [E7.coord_add, E7.coord_smul, map_sub, GroupAux.coord_signIso, trh_B_coord, if_neg h1, if_neg h6,
    smul_eq_mul]
  ring

end Approx
end EinsteinSmallDiameter
