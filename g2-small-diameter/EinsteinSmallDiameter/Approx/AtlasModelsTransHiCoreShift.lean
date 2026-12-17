import EinsteinSmallDiameter.Approx.AtlasModelsTransHiCore

/-!
# `trh_core_shift`: the member-level transition with a circle offset `κ`

Same as `trh_core`, but the base transition is `ℓ x = trhAff x + κ e₀`: the circle part of the image is irrelevant for the
base identity, and the hypothesis is only that `ℓ U ⊆ B(w, rad w)`. Needed when the target centre `w` is far from `trhAff v`
in the circle coordinate (circle shifts of allowed maps).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models BulkTorsion

local notation "𝓘₇" => 𝓘(ℝ, E7)

set_option maxHeartbeats 800000 in
/-- **C4 (the member-level transition).** Hypotheses: model and scales (`TrhModel`,
`TrhScale`), reading errors `≤ δ` with first derivatives on every chart ball (`trh_read`), admissible `v, w`, deck
element `h` with sign class `ε`, open convex `U ⊆ B(v, rad v)` with `trhAff U ⊆ B(w, rad w)`, a point `x₀ ∈ U` and a
target circle value `a`. Conclusion: `τ`, `C²` on `U`, with the upstairs identity `Φ_w(τ x − w) = h • Φ_v(x − v)`,
`τ = trhAff` except in the circle coordinate, `|τ⁰(x₀) − a| ≤ π g_s/s`, and `‖D^j(τ − trhAff)‖ ≤ (1 + ‖trhAffL‖)² δ`.
Plan: `A x := Φ_w(trhAff x − w)`, `B' x := Φ_v(x − v)`, smooth on `U` (`trh_geo_smooth` composed with the affine maps);
base: `trh_geo_base` twice, `trh_aff_base` with `hdeck := trh_deck_E … hh` and `D.proj_lift`/`actPihat_apply_coe` for
`bulkProj (h • B' x) = h (bulkProj (B' x))`; `bsa_angle_deck` gives `α`; shift `α` by `2π n` (`bsa_rotB_int`)
to place `trhAff⁰(x₀) + (g_s/s) α(x₀)` within `π g_s/s` of `a`; `τ x := trhAff x + ((g_s/s) α x) • E7.e 0`;
identity by `trh_chartUp_rot` (`s · (g_s/s) α / g_s = α`); jets: `f = (g_s/s) α` satisfies `trh_angle_jets`'s `hf` with
`c = sgn ε 0` (`hh.2`), `ev = trhErr v (· − v)`, `ew = trhErr w`, `ℓ = trhAff − w`, `T = trhAffL`: divide the identity
of `bsa_angle_deck` by `s`, rewrite both `θ̃`-values by `trh_theta_comp`, `s⁻¹ reading = dx⁰ + trhErr`,
`abxJ (coord 0) ![T ξ] = sgn ε 0 · ξ⁰` (`trh_affL_coord0`), so the `dx⁰` terms cancel; translation `x ↦ x − v`
preserves the jet bounds (`iteratedFDeriv_comp_sub`). `τ − trhAff = f • e₀` has the same jet norms as `f`. -/
theorem trh_core_shift (I : ConstructionInput) (p₀ : BulkCover I.D) {s : ℝ} (m : FlatModel) {R : ℝ}
    (hm : TrhModel I.P (bulkProj I.D p₀) s m R) (hsc : TrhScale I s R) {δ : ℝ} (hδ : 0 ≤ δ)
    (hread : ∀ v ∈ m.Adm R, ContDiffOn ℝ 1 (trhErr I p₀ s v) (ball 0 (m.rad v)) ∧
      ∀ y ∈ ball (0 : E7) (m.rad v), ∀ j ≤ 1, ‖iteratedFDeriv ℝ j (trhErr I p₀ s v) y‖ ≤ δ)
    {v w : E7} (hv : v ∈ m.Adm R) (hw : w ∈ m.Adm R) (h : Pihat) (ε : Fin 7 → Bool) (hh : TrhSign I.P h ε)
    (κ : ℝ) {U : Set E7} (hUo : IsOpen U) (hUc : Convex ℝ U) (hUv : U ⊆ ball v (m.rad v))
    (hUw : ∀ x ∈ U, trhAff I.P s ε (trhDelta I.P s h (toE6 (bulkProj I.D p₀))) v w x + κ • E7.e 0 ∈
      ball w (m.rad w))
    {x₀ : E7} (hx₀ : x₀ ∈ U) (a : ℝ) :
    ∃ τ : E7 → E7, ContDiffOn ℝ 2 τ U ∧
      (∀ x ∈ U, bulkChartUp I (mdlCentre I p₀ s w) s (τ x - w) = h • bulkChartUp I (mdlCentre I p₀ s v) s (x - v)) ∧
      (∀ x, ∀ i : Fin 7, i ≠ 0 →
        E7.coord i (τ x) = E7.coord i (trhAff I.P s ε (trhDelta I.P s h (toE6 (bulkProj I.D p₀))) v w x)) ∧
      |E7.coord 0 (τ x₀) - a| ≤ Real.pi * I.P.gs / s ∧
      ∀ x ∈ U, ∀ j, 1 ≤ j → j ≤ 2 → ‖iteratedFDeriv ℝ j
        (fun x => τ x - (trhAff I.P s ε (trhDelta I.P s h (toE6 (bulkProj I.D p₀))) v w x + κ • E7.e 0)) x‖ ≤
          (1 + ‖trhAffL I.P s ε (trhDelta I.P s h (toE6 (bulkProj I.D p₀))) v w‖) ^ 2 * δ := by
  -- notation
  set u₀ : E6 := toE6 (bulkProj I.D p₀) with hu₀
  set δ₀ : E7 := trhDelta I.P s h u₀ with hδ₀
  set ℓ : E7 → E7 := fun x => trhAff I.P s ε δ₀ v w x + κ • E7.e 0 with hℓdef
  set T : E7 →L[ℝ] E7 := trhAffL I.P s ε δ₀ v w with hTdef
  set Φv : E7 → BulkCover I.D := bulkChartUp I (mdlCentre I p₀ s v) s with hΦv
  set Φw : E7 → BulkCover I.D := bulkChartUp I (mdlCentre I p₀ s w) s with hΦw
  have hs : 0 < s := hsc.pos
  have hR0 : 0 < R := by linarith [hsc.R_ge]
  have hgs := I.P.gs_pos
  have hℓd : ∀ x, HasFDerivAt ℓ T x := fun x => (trh_aff_hasFDerivAt I.P s ε δ₀ v w x).add_const _
  have hℓc : ContDiff ℝ ∞ ℓ := (trh_aff_contDiff I.P s ε δ₀ v w).add contDiff_const
  have hv16 : ∀ x, v16 (ℓ x - w) = v16 (trhAff I.P s ε δ₀ v w x - w) := fun x => by
    ext j
    simp [hℓdef, trh_v16_coord, Fin.succ_ne_zero]
  -- offsets lie in the chart balls
  have hUv0 : ∀ x ∈ U, x - v ∈ ball (0 : E7) (m.rad v) := fun x hx => by
    have := hUv hx
    rw [mem_ball, dist_eq_norm] at this
    rw [mem_ball, dist_zero_right]
    exact this
  have hUw0 : ∀ x ∈ U, ℓ x - w ∈ ball (0 : E7) (m.rad w) := fun x hx => by
    have := hUw x hx
    rw [mem_ball, dist_eq_norm] at this
    rw [mem_ball, dist_zero_right]
    exact this
  -- the two maps into the bulk cover
  set A : E7 → BulkCover I.D := fun x => Φw (ℓ x - w) with hAdef
  set B' : E7 → BulkCover I.D := fun x => Φv (x - v) with hBdef
  have hsmv := trh_geo_smooth hm hsc hv
  have hsmw := trh_geo_smooth hm hsc hw
  have hΦvAt : ∀ y ∈ ball (0 : E7) (m.rad v), ContMDiffAt 𝓘₇ 𝓘₇ ∞ Φv y := fun y hy =>
    (hsmv y hy).contMDiffAt (isOpen_ball.mem_nhds hy)
  have hΦwAt : ∀ y ∈ ball (0 : E7) (m.rad w), ContMDiffAt 𝓘₇ 𝓘₇ ∞ Φw y := fun y hy =>
    (hsmw y hy).contMDiffAt (isOpen_ball.mem_nhds hy)
  have hA : ContMDiffOn 𝓘₇ 𝓘₇ ∞ A U := fun x hx =>
    ((hΦwAt _ (hUw0 x hx)).comp x ((hℓc.sub contDiff_const).contMDiff.contMDiffAt)).contMDiffWithinAt
  have hB : ContMDiffOn 𝓘₇ 𝓘₇ ∞ B' U := fun x hx =>
    ((hΦvAt _ (hUv0 x hx)).comp x ((contDiff_id.sub contDiff_const).contMDiff.contMDiffAt)).contMDiffWithinAt
  -- same base point up to `h`
  have hproj_smul : ∀ z : BulkCover I.D, bulkProj I.D (h • z) = (h.1 : Equiv.Perm H) (bulkProj I.D z) := by
    intro z
    show ((I.D.proj (I.D.lift h z.1) : HcircOpens) : H) = _
    rw [I.D.proj_lift]
    rfl
  have hπ : ∀ x ∈ U, bulkProj I.D (A x) = bulkProj I.D (h • B' x) := by
    intro x hx
    apply toE6.injective
    rw [hproj_smul]
    have e1 := trh_geo_base hm hsc hw (ℓ x - w) (hUw0 x hx)
    have e2 := trh_geo_base hm hsc hv (x - v) (hUv0 x hx)
    have e3 := trh_aff_base I.P s (h.1 : Equiv.Perm H) ε δ₀ u₀ (trh_deck_E I.P hs.ne' h ε hh u₀) v w x
    show toE6 (bulkProj I.D (Φw (ℓ x - w))) = toE6 ((h.1 : Equiv.Perm H) (bulkProj I.D (Φv (x - v))))
    rw [e1, hv16 x, e3, ← e2, Equiv.symm_apply_apply]
  obtain ⟨α, hαs, hαeq, hαd⟩ := bsa_angle_deck I hUo hUc h hA hB hπ
  -- the circle period and the choice of the branch
  set c : ℝ := I.P.gs / s with hc
  have hc0 : 0 < c := div_pos hgs hs
  obtain ⟨n, hn⟩ := trh_round (E7.coord 0 (ℓ x₀) + c * α x₀ - a) (2 * Real.pi * c) (by positivity)
  set α' : E7 → ℝ := fun x => α x + (n : ℝ) * (2 * Real.pi) with hα'
  have hbranch : |E7.coord 0 (ℓ x₀) + c * α' x₀ - a| ≤ Real.pi * I.P.gs / s := by
    have e : E7.coord 0 (ℓ x₀) + c * α' x₀ - a = E7.coord 0 (ℓ x₀) + c * α x₀ - a + n * (2 * Real.pi * c) := by
      simp only [hα']; ring
    rw [e]
    refine hn.trans (le_of_eq ?_)
    rw [hc]; ring
  have hα'eq : ∀ x ∈ U, h • B' x = rotB I (α' x) (A x) := by
    intro x hx
    rw [hαeq x hx, hα', bsa_rotB_add, bsa_rotB_int]
  -- the transition
  refine ⟨fun x => ℓ x + (c * α' x) • E7.e 0, ?_, ?_, ?_, ?_, ?_⟩
  · have hα's : ContDiffOn ℝ ∞ α' U := hαs.add contDiffOn_const
    exact (hℓc.contDiffOn.add ((contDiffOn_const.mul hα's).smul contDiffOn_const)).of_le (by norm_cast)
  · intro x hx
    have e : ℓ x + (c * α' x) • E7.e 0 - w = (ℓ x - w) + (c * α' x) • E7.e 0 := by abel
    show Φw (ℓ x + (c * α' x) • E7.e 0 - w) = h • B' x
    rw [e, hΦw, trh_chartUp_rot, hα'eq x hx]
    congr 1
    rw [hc]; field_simp
  · intro x i hi
    simp [hℓdef, hi]
  · simpa using hbranch
  · intro x hx j hj1 hj2
    set f : E7 → ℝ := fun y => c * α' y with hfdef
    have hα's : ContDiffOn ℝ ∞ α' U := hαs.add contDiffOn_const
    have hfs : ContDiffOn ℝ ∞ f U := contDiffOn_const.mul hα's
    -- the error functions as covectors
    set ev : E7 → (E7 →L[ℝ] ℝ) := fun y => trhJ (trhErr I p₀ s v (y - v)) with hevdef
    set ew : E7 → (E7 →L[ℝ] ℝ) := fun y => trhJ (trhErr I p₀ s w y) with hewdef
    have hrv := hread v hv
    have hrw := hread w hw
    have hev1 : ContDiffOn ℝ 1 (fun y => trhErr I p₀ s v (y - v)) U :=
      hrv.1.comp (contDiff_id.sub contDiff_const).contDiffOn (fun y hy => hUv0 y hy)
    have hev : ContDiffOn ℝ 1 ev U := trhJ.contDiff.comp_contDiffOn hev1
    have hew : ContDiffOn ℝ 1 ew (ball 0 (m.rad w)) := trhJ.contDiff.comp_contDiffOn hrw.1
    have hevb : ∀ y ∈ U, ∀ j ≤ 1, ‖iteratedFDeriv ℝ j ev y‖ ≤ δ := by
      intro y hy j hj
      rw [trh_J_jets hUo hev1 hy hj, iteratedFDeriv_comp_sub]
      exact hrv.2 _ (hUv0 y hy) j hj
    have hewb : ∀ y ∈ ball (0 : E7) (m.rad w), ∀ j ≤ 1, ‖iteratedFDeriv ℝ j ew y‖ ≤ δ := by
      intro y hy j hj
      rw [trh_J_jets isOpen_ball hrw.1 hy hj]
      exact hrw.2 y hy j hj
    have hsgn : |GroupAux.sgn ε 0| ≤ 1 := by unfold GroupAux.sgn; split_ifs <;> simp
    -- readings in terms of the errors
    have eR : ∀ (z : E7) (q ζ : E7), chartReading (bulkChartUp I (mdlCentre I p₀ s z) s) (thetaCover I.D).val q ![ζ] =
        s * (trhErr I p₀ s z q ![ζ] + E7.coord 0 ζ) := by
      intro z q ζ
      have : trhErr I p₀ s z q ![ζ] = s⁻¹ * chartReading (bulkChartUp I (mdlCentre I p₀ s z) s) (thetaCover I.D).val q ![ζ]
          - E7.coord 0 ζ := by
        simp only [trhErr, ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
          abxJ_apply]
      rw [this]
      field_simp
      ring
    have hfd : ∀ y ∈ U, HasFDerivAt f (GroupAux.sgn ε 0 • ev y - (ew (ℓ y - w)).comp T) y := by
      intro y hy
      have hαdf : DifferentiableAt ℝ α y := (hαs.differentiableOn (by simp) y hy).differentiableAt (hUo.mem_nhds hy)
      have h1 : HasFDerivAt f (c • fderiv ℝ α y) y := by
        have := (hαdf.hasFDerivAt.add_const ((n : ℝ) * (2 * Real.pi))).const_mul c
        simpa [hfdef, hα'] using this
      refine h1.congr_fderiv ?_
      ext ξ
      have hd := hαd y hy ξ
      have hB1 := trh_theta_comp I Φv (fun z => z - v) (ContinuousLinearMap.id ℝ E7) y ((hasFDerivAt_id y).sub_const v)
        ((hΦvAt _ (hUv0 y hy)).mdifferentiableAt (by simp)) ξ
      have hA1 := trh_theta_comp I Φw (fun z => ℓ z - w) T y ((hℓd y).sub_const w)
        ((hΦwAt _ (hUw0 y hy)).mdifferentiableAt (by simp)) ξ
      simp only [hBdef, hAdef] at hd
      rw [hB1, hA1, eR v, eR w, hh.2, trh_affL_coord0] at hd
      simp only [ContinuousLinearMap.id_apply] at hd
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
        smul_eq_mul, hevdef, hewdef, trh_J_apply, ContinuousLinearMap.id_apply]
      have hF : I.P.gs * fderiv ℝ α y ξ = s * (GroupAux.sgn ε 0 * trhErr I p₀ s v (y - v) ![ξ] -
          trhErr I p₀ s w (ℓ y - w) ![T ξ]) := by
        rw [← hd]; ring
      rw [hc, div_mul_eq_mul_div, hF]
      field_simp
    have key := trh_angle_jets hUo isOpen_ball (fun y => (hℓd y).sub_const w) hUw0 hsgn hδ hev hew hevb hewb hfd
      x hx j hj1 hj2
    have hfun : (fun y => (ℓ y + (c * α' y) • E7.e 0) - ℓ y) =
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (E7.e 0)) ∘ f := by
      funext y; simp [hfdef]
    have hfat : ContDiffAt ℝ j f x :=
      (hfs.contDiffAt (hUo.mem_nhds hx)).of_le (by exact_mod_cast le_top)
    have he0 : ‖E7.e 0‖ ≤ 1 := by
      have h2 : ‖E7.e 0‖ ^ 2 = 1 := by rw [E7.norm_sq_eq]; simp
      nlinarith [norm_nonneg (E7.e 0)]
    have hL : ‖ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (E7.e 0)‖ ≤ 1 := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      have := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := ℝ)
      nlinarith [norm_nonneg (ContinuousLinearMap.id ℝ ℝ), norm_nonneg (E7.e 0)]
    show ‖iteratedFDeriv ℝ j (fun y => (ℓ y + (c * α' y) • E7.e 0) - ℓ y) x‖ ≤ (1 + ‖T‖) ^ 2 * δ
    rw [hfun, ContinuousLinearMap.iteratedFDeriv_comp_left _ hfat le_rfl]
    refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
    calc _ ≤ 1 * ‖iteratedFDeriv ℝ j f x‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact key

end Approx
end EinsteinSmallDiameter
