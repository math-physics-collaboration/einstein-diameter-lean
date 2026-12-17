import EinsteinSmallDiameter.Approx.AtlasModelsTransHiAngle
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighCompatAux1
import EinsteinSmallDiameter.Approx.AtlasBulkFlowAux4

/-!
# Transitions of flow charts, abstract form: `tra_core`

The member-level transition theorem `trh_core` of the bulkHigh charts, restated for ABSTRACT charts
`Φ_v, Φ_w : E7 → BulkCover` (so that it serves the bulkHigh charts `mdlPsi`, centred at `y₀`, and the array charts
`arrPsi`, which are `Φ_F`-conjugate flow charts centred over a meeting point `o`): the only inputs are
* smoothness of `Φ_v` on `B(0, r_v)` and of `Φ_w` on `B(0, r_w)`;
* the circle coordinate of `Φ_w` is a rotation (`Φ_w(y + t e₀) = rot(s t/g_s) Φ_w(y)`);
* `θ̃`-reading errors `s⁻¹Φ^*θ̃ − dx⁰` (`traErr`) of size `≤ δ` with first derivatives;
* an affine (or smooth) base transition `ℓ` with constant derivative `T`, `(Tζ)⁰ = w(h) ζ⁰`;
* the BASE identity `π(Φ_w(ℓ x − w)) = π(h • Φ_v(x − v))` on `U` (the caller proves it by algebra).
Conclusion: `τ = ℓ + f e₀` with `Φ_w(τ x − w) = h • Φ_v(x − v)`, a prescribed circle value at one point up to
`π g_s/s`, and `‖D^j(τ − ℓ)‖ ≤ (1 + ‖T‖)² δ` (`j = 1, 2`). No model, no `TrhModel`, no `TrhScale`.
The circle constant of the trh-K3 model is part of `ℓ` here (any constant `κ e₀` may be added to `ℓ`).

`tra_chartUp_rot`, `tra_round`, `tra_theta_comp` are copies of `trh_chartUp_rot`, `trh_round`, `trh_theta_comp`
(`AtlasModelsTransHiCore`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models BulkTorsion

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- The error of the `θ̃`-reading of an abstract chart `Φ` at scale `s`: `s⁻¹ Φ^*θ̃ − dx⁰`. -/
noncomputable def traErr (I : ConstructionInput) (Φ : E7 → BulkCover I.D) (s : ℝ) : E7 → Alt 1 :=
  fun y => s⁻¹ • chartReading Φ (thetaCover I.D).val y - abxJ (E7.coord 0)

/-- The circle coordinate of a bulk chart is a rotation (copy of `trh_chartUp_rot`). -/
theorem tra_chartUp_rot (I : ConstructionInput) (c : BulkCover I.D) (s t : ℝ) (y : E7) :
    bulkChartUp I c s (y + t • E7.e 0) = rotB I (s * t / I.P.gs) (bulkChartUp I c s y) := by
  have hv : v16 (y + t • E7.e 0) = v16 y := by
    ext j
    simp [trh_v16_coord, Fin.succ_ne_zero]
  unfold bulkChartUp
  rw [hv, ← bsa_rotB_add]
  congr 1
  rw [map_add, map_smul, E7.coord_e, if_pos rfl, smul_eq_mul, mul_one]
  ring

/-- Every real `Z` is within `P/2` of `P ℤ` (copy of `trh_round`). -/
theorem tra_round (Z P : ℝ) (hP : 0 < P) : ∃ n : ℤ, |Z + n * P| ≤ P / 2 := by
  refine ⟨round (-Z / P), ?_⟩
  have hr := abs_sub_round (-Z / P)
  have key : Z + (round (-Z / P) : ℝ) * P = -(P * (-Z / P - round (-Z / P))) := by
    field_simp
    ring
  rw [key, abs_neg, abs_mul, abs_of_pos hP]
  calc P * |-Z / P - (round (-Z / P) : ℝ)| ≤ P * (1 / 2) := mul_le_mul_of_nonneg_left hr hP.le
    _ = P / 2 := by ring

/-- Chain rule for `θ̃`-values (copy of `trh_theta_comp`). -/
theorem tra_theta_comp (I : ConstructionInput) (Φ : E7 → BulkCover I.D) (ℓ : E7 → E7) (T : E7 →L[ℝ] E7) (x : E7)
    (hℓ : HasFDerivAt ℓ T x) (hΦ : MDifferentiableAt 𝓘₇ 𝓘₇ Φ (ℓ x)) (ξ : E7) :
    atPoint (thetaCover I.D).val (Φ (ℓ x)) ![(mfderiv 𝓘₇ 𝓘₇ (fun y => Φ (ℓ y)) x ξ : E7)] =
      chartReading Φ (thetaCover I.D).val (ℓ x) ![T ξ] := by
  have hℓm : MDifferentiableAt 𝓘₇ 𝓘₇ ℓ x := hℓ.differentiableAt.mdifferentiableAt
  have hc := mfderiv_comp x hΦ hℓm
  have hT : mfderiv 𝓘₇ 𝓘₇ ℓ x = T := by rw [mfderiv_eq_fderiv]; exact hℓ.fderiv
  have e : mfderiv 𝓘₇ 𝓘₇ (fun y => Φ (ℓ y)) x ξ = mfderiv 𝓘₇ 𝓘₇ Φ (ℓ x) (T ξ) := by
    rw [show (fun y => Φ (ℓ y)) = Φ ∘ ℓ from rfl, hc, hT]
    rfl
  rw [e]
  show (thetaCover I.D).val (Φ (ℓ x)) ![mfderiv 𝓘₇ 𝓘₇ Φ (ℓ x) (T ξ)] =
    (thetaCover I.D).val (Φ (ℓ x)) (fun i => mfderiv 𝓘₇ 𝓘₇ Φ (ℓ x) (![T ξ] i))
  congr 1
  funext i
  fin_cases i
  rfl

/-- The orientation character is `±1`. -/
theorem tra_w_abs (h : Pihat) : |(((wPihat h : ℤˣ) : ℤ) : ℝ)| ≤ 1 := by
  rcases Int.units_eq_one_or (wPihat h) with e | e <;> rw [e] <;> simp

set_option maxHeartbeats 800000 in
/-- **C0 (abstract member-level transition).** See the module docstring. Proof: copy of `trh_core` with
the model-specific inputs (`trh_geo_smooth`, `trh_geo_base`, `trh_read`, `trh_chartUp_rot`, `trh_affL_coord0`)
replaced by the hypotheses `hsmv`, `hsmw`, `hπ`, `hrv`, `hrw`, `hrot`, `hT0`. -/
theorem tra_core (I : ConstructionInput) {s : ℝ} (hs : 0 < s) {Φv Φw : E7 → BulkCover I.D} {rv rw δ : ℝ}
    (hδ : 0 ≤ δ)
    (hsmv : ContMDiffOn 𝓘₇ 𝓘₇ ∞ Φv (ball 0 rv)) (hsmw : ContMDiffOn 𝓘₇ 𝓘₇ ∞ Φw (ball 0 rw))
    (hrot : ∀ (y : E7) (t : ℝ), Φw (y + t • E7.e 0) = rotB I (s * t / I.P.gs) (Φw y))
    (hrv : ContDiffOn ℝ 1 (traErr I Φv s) (ball 0 rv) ∧
      ∀ y ∈ ball (0 : E7) rv, ∀ j ≤ 1, ‖iteratedFDeriv ℝ j (traErr I Φv s) y‖ ≤ δ)
    (hrw : ContDiffOn ℝ 1 (traErr I Φw s) (ball 0 rw) ∧
      ∀ y ∈ ball (0 : E7) rw, ∀ j ≤ 1, ‖iteratedFDeriv ℝ j (traErr I Φw s) y‖ ≤ δ)
    (h : Pihat) {ℓ : E7 → E7} {T : E7 →L[ℝ] E7} (hℓd : ∀ x, HasFDerivAt ℓ T x) (hℓc : ContDiff ℝ ∞ ℓ)
    (hT0 : ∀ ζ : E7, E7.coord 0 (T ζ) = (((wPihat h : ℤˣ) : ℤ) : ℝ) * E7.coord 0 ζ)
    {v w : E7} {U : Set E7} (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hUv0 : ∀ x ∈ U, x - v ∈ ball (0 : E7) rv) (hUw0 : ∀ x ∈ U, ℓ x - w ∈ ball (0 : E7) rw)
    (hπ : ∀ x ∈ U, bulkProj I.D (Φw (ℓ x - w)) = bulkProj I.D (h • Φv (x - v)))
    {x₀ : E7} (hx₀ : x₀ ∈ U) (a : ℝ) :
    ∃ τ : E7 → E7, ContDiffOn ℝ 2 τ U ∧
      (∀ x ∈ U, Φw (τ x - w) = h • Φv (x - v)) ∧
      (∀ x, ∀ i : Fin 7, i ≠ 0 → E7.coord i (τ x) = E7.coord i (ℓ x)) ∧
      |E7.coord 0 (τ x₀) - a| ≤ Real.pi * I.P.gs / s ∧
      ∀ x ∈ U, ∀ j, 1 ≤ j → j ≤ 2 → ‖iteratedFDeriv ℝ j (fun x => τ x - ℓ x) x‖ ≤ (1 + ‖T‖) ^ 2 * δ := by
  have hgs := I.P.gs_pos
  have hΦvAt : ∀ y ∈ ball (0 : E7) rv, ContMDiffAt 𝓘₇ 𝓘₇ ∞ Φv y := fun y hy =>
    (hsmv y hy).contMDiffAt (isOpen_ball.mem_nhds hy)
  have hΦwAt : ∀ y ∈ ball (0 : E7) rw, ContMDiffAt 𝓘₇ 𝓘₇ ∞ Φw y := fun y hy =>
    (hsmw y hy).contMDiffAt (isOpen_ball.mem_nhds hy)
  set A : E7 → BulkCover I.D := fun x => Φw (ℓ x - w) with hAdef
  set B' : E7 → BulkCover I.D := fun x => Φv (x - v) with hBdef
  have hA : ContMDiffOn 𝓘₇ 𝓘₇ ∞ A U := fun x hx =>
    ((hΦwAt _ (hUw0 x hx)).comp x ((hℓc.sub contDiff_const).contMDiff.contMDiffAt)).contMDiffWithinAt
  have hB : ContMDiffOn 𝓘₇ 𝓘₇ ∞ B' U := fun x hx =>
    ((hΦvAt _ (hUv0 x hx)).comp x ((contDiff_id.sub contDiff_const).contMDiff.contMDiffAt)).contMDiffWithinAt
  obtain ⟨α, hαs, hαeq, hαd⟩ := bsa_angle_deck I hUo hUc h hA hB hπ
  set c : ℝ := I.P.gs / s with hc
  have hc0 : 0 < c := div_pos hgs hs
  obtain ⟨n, hn⟩ := tra_round (E7.coord 0 (ℓ x₀) + c * α x₀ - a) (2 * Real.pi * c) (by positivity)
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
  refine ⟨fun x => ℓ x + (c * α' x) • E7.e 0, ?_, ?_, ?_, ?_, ?_⟩
  · have hα's : ContDiffOn ℝ ∞ α' U := hαs.add contDiffOn_const
    exact (hℓc.contDiffOn.add ((contDiffOn_const.mul hα's).smul contDiffOn_const)).of_le (by norm_cast)
  · intro x hx
    have e : ℓ x + (c * α' x) • E7.e 0 - w = (ℓ x - w) + (c * α' x) • E7.e 0 := by abel
    show Φw (ℓ x + (c * α' x) • E7.e 0 - w) = h • B' x
    rw [e, hrot, hα'eq x hx]
    congr 1
    rw [hc]; field_simp
  · intro x i hi
    simp [hi]
  · simpa using hbranch
  · intro x hx j hj1 hj2
    set f : E7 → ℝ := fun y => c * α' y with hfdef
    have hα's : ContDiffOn ℝ ∞ α' U := hαs.add contDiffOn_const
    have hfs : ContDiffOn ℝ ∞ f U := contDiffOn_const.mul hα's
    set ev : E7 → (E7 →L[ℝ] ℝ) := fun y => trhJ (traErr I Φv s (y - v)) with hevdef
    set ew : E7 → (E7 →L[ℝ] ℝ) := fun y => trhJ (traErr I Φw s y) with hewdef
    have hev1 : ContDiffOn ℝ 1 (fun y => traErr I Φv s (y - v)) U :=
      hrv.1.comp (contDiff_id.sub contDiff_const).contDiffOn (fun y hy => hUv0 y hy)
    have hev : ContDiffOn ℝ 1 ev U := trhJ.contDiff.comp_contDiffOn hev1
    have hew : ContDiffOn ℝ 1 ew (ball 0 rw) := trhJ.contDiff.comp_contDiffOn hrw.1
    have hevb : ∀ y ∈ U, ∀ j ≤ 1, ‖iteratedFDeriv ℝ j ev y‖ ≤ δ := by
      intro y hy j hj
      rw [trh_J_jets hUo hev1 hy hj, iteratedFDeriv_comp_sub]
      exact hrv.2 _ (hUv0 y hy) j hj
    have hewb : ∀ y ∈ ball (0 : E7) rw, ∀ j ≤ 1, ‖iteratedFDeriv ℝ j ew y‖ ≤ δ := by
      intro y hy j hj
      rw [trh_J_jets isOpen_ball hrw.1 hy hj]
      exact hrw.2 y hy j hj
    have hsgn := tra_w_abs h
    have eR : ∀ (Φ : E7 → BulkCover I.D) (q ζ : E7), chartReading Φ (thetaCover I.D).val q ![ζ] =
        s * (traErr I Φ s q ![ζ] + E7.coord 0 ζ) := by
      intro Φ q ζ
      have : traErr I Φ s q ![ζ] = s⁻¹ * chartReading Φ (thetaCover I.D).val q ![ζ] - E7.coord 0 ζ := by
        simp only [traErr, ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
          abxJ_apply]
      rw [this]
      field_simp
      ring
    have hfd : ∀ y ∈ U, HasFDerivAt f ((((wPihat h : ℤˣ) : ℤ) : ℝ) • ev y - (ew (ℓ y - w)).comp T) y := by
      intro y hy
      have hαdf : DifferentiableAt ℝ α y := (hαs.differentiableOn (by simp) y hy).differentiableAt (hUo.mem_nhds hy)
      have h1 : HasFDerivAt f (c • fderiv ℝ α y) y := by
        have := (hαdf.hasFDerivAt.add_const ((n : ℝ) * (2 * Real.pi))).const_mul c
        simpa [hfdef, hα'] using this
      refine h1.congr_fderiv ?_
      ext ξ
      have hd := hαd y hy ξ
      have hB1 := tra_theta_comp I Φv (fun z => z - v) (ContinuousLinearMap.id ℝ E7) y ((hasFDerivAt_id y).sub_const v)
        ((hΦvAt _ (hUv0 y hy)).mdifferentiableAt (by simp)) ξ
      have hA1 := tra_theta_comp I Φw (fun z => ℓ z - w) T y ((hℓd y).sub_const w)
        ((hΦwAt _ (hUw0 y hy)).mdifferentiableAt (by simp)) ξ
      simp only [hBdef, hAdef] at hd
      rw [hB1, hA1, eR Φv, eR Φw, hT0] at hd
      simp only [ContinuousLinearMap.id_apply] at hd
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
        smul_eq_mul, hevdef, hewdef, trh_J_apply, ContinuousLinearMap.id_apply]
      have hF : I.P.gs * fderiv ℝ α y ξ = s * ((((wPihat h : ℤˣ) : ℤ) : ℝ) * traErr I Φv s (y - v) ![ξ] -
          traErr I Φw s (ℓ y - w) ![T ξ]) := by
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
    rw [hfun, ContinuousLinearMap.iteratedFDeriv_comp_left _ hfat le_rfl]
    refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
    calc _ ≤ 1 * ‖iteratedFDeriv ℝ j f x‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact key

/-- A transition may be shifted by a multiple of the circle period (copy of `trh_shift`). -/
theorem tra_shift (I : ConstructionInput) {Φ : E7 → BulkCover I.D} {s : ℝ} (hs : s ≠ 0)
    (hrot : ∀ (y : E7) (t : ℝ), Φ (y + t • E7.e 0) = rotB I (s * t / I.P.gs) (Φ y)) (z : BulkCover I.D)
    (y : E7) (hy : Φ y = z) (n : ℤ) :
    Φ (y + ((n : ℝ) * (2 * Real.pi) * I.P.gs / s) • E7.e 0) = z := by
  have hg := I.P.gs_pos.ne'
  rw [hrot]
  have : s * ((n : ℝ) * (2 * Real.pi) * I.P.gs / s) / I.P.gs = (n : ℝ) * (2 * Real.pi) := by
    field_simp
  rw [this, bsa_rotB_int, hy]

end Approx
end EinsteinSmallDiameter
