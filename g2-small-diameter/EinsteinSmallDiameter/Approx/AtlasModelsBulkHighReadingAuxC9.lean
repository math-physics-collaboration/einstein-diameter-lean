import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighReadingAuxC8

/-!
# Reading lemmas, `C³` lemmas, part 1

`hiC_phi_c3`: for the radial chart on `B(0, r)`, `r ≤ 1`, and `K₂ R³(m̃ρ + E R) ≤ 1`: `f = ρ⁻³Φ^*φ_add` is `C³`, `‖D^j f‖ ≤ A`
(`j ≤ 3`), positive, with metric `≥ A⁻¹` (the proof of `cvr_phi_gen` with the closeness estimates of L3, L4 in place of `r ≤ cB`).
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Set Filter Topology Bundle Manifold Metric

set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 3

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Curv RminLip BulkTorsion ChartNorm

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

/-- A linear map moving every vector by at most half its length is invertible: positive forms stay positive. -/
theorem hiC_pos_of_near {w : Alt 3} (hw : IsPositive w) (Λ : E7 →L[ℝ] E7) (hΛ : ∀ v, ‖Λ v - v‖ ≤ 1 / 2 * ‖v‖) :
    IsPositive (pullAlt Λ w) := by
  have hn : ∀ v, ‖v‖ / 2 ≤ ‖Λ v‖ := fun v => by
    have := hΛ v
    have h2 : ‖v‖ ≤ ‖Λ v‖ + ‖Λ v - v‖ := by
      calc ‖v‖ = ‖Λ v - (Λ v - v)‖ := by congr 1; abel
        _ ≤ ‖Λ v‖ + ‖Λ v - v‖ := norm_sub_le _ _
    linarith
  have hinj : Function.Injective Λ := by
    intro a b hab
    have h0 : Λ (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have := hn (a - b)
    rw [h0, norm_zero] at this
    have : ‖a - b‖ = 0 := by linarith [norm_nonneg (a - b)]
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  have hsurj : Function.Surjective Λ :=
    LinearMap.injective_iff_surjective.1 (show Function.Injective (Λ : E7 →ₗ[ℝ] E7) from hinj)
  set B : E7 ≃L[ℝ] E7 := ContinuousLinearEquiv.ofBijective Λ
    (LinearMap.ker_eq_bot.2 hinj) (LinearMap.range_eq_top.2 hsurj) with hB
  exact csAux_isPositive_pullAlt hw B

/-- `Lam − id` is small when `ℓ` is close to `coord₀` and `m̃ρ` is small (`‖x‖ ≤ 1`). -/
theorem hiC_Lam_near (I : ConstructionInput) (Φ : E7 → BulkCover I.D) {U : Set E7} (hU : IsOpen U)
    (hΦ : ∀ p ∈ U, ContMDiffAt 𝓘₇ 𝓘₇ ∞ Φ p) {ρ : ℝ} (hρ : 0 < ρ) (u : E6)
    (hG : ∀ p ∈ U, toE6 (bulkProj I.D (Φ p)) = abxBase I.P ρ u p) {p : E7} (hp : p ∈ U) (hp1 : ‖p‖ ≤ 1) (w : E7) :
    ‖Lam I Φ ρ p w - w‖ ≤ (12 * (Scales.mt I.P * ρ) +
      ‖ρ⁻¹ • chartReading Φ (thetaCover I.D).val p - abxJ (E7.coord 0)‖) * ‖w‖ := by
  rw [cvr_Lam_eq I Φ hU hΦ ρ u hG hp]
  have h0 := hiC_lam0 I.P hρ
  have hw : (ρ⁻¹ • abxLam I.P ρ 0) w + (cvrS (abxJ (E7.coord 0))) w = w := by
    have := congrArg (fun L => L w) h0
    simpa using this
  have e : (ρ⁻¹ • abxLam I.P ρ p + cvrS (ρ⁻¹ • chartReading Φ (thetaCover I.D).val p)) w - w =
      (ρ⁻¹ • abxLam I.P ρ p - ρ⁻¹ • abxLam I.P ρ 0) w +
        cvrS (ρ⁻¹ • chartReading Φ (thetaCover I.D).val p - abxJ (E7.coord 0)) w := by
    rw [← sub_eq_zero]
    have : (ρ⁻¹ • abxLam I.P ρ p + cvrS (ρ⁻¹ • chartReading Φ (thetaCover I.D).val p)) w - w -
        ((ρ⁻¹ • abxLam I.P ρ p - ρ⁻¹ • abxLam I.P ρ 0) w +
        cvrS (ρ⁻¹ • chartReading Φ (thetaCover I.D).val p - abxJ (E7.coord 0)) w) =
        ((ρ⁻¹ • abxLam I.P ρ 0) w + (cvrS (abxJ (E7.coord 0))) w) - w := by
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, map_sub]
      abel
    rw [this, hw, sub_self]
  rw [e]
  have hm := abx_mt_nonneg I.P
  have b1 : ‖(ρ⁻¹ • abxLam I.P ρ p - ρ⁻¹ • abxLam I.P ρ 0) w‖ ≤ 12 * (Scales.mt I.P * ρ) * ‖w‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      ((hiC_lamh_sub I.P hρ p).trans (by
        calc 12 * (Scales.mt I.P * ρ) * ‖p‖ ≤ 12 * (Scales.mt I.P * ρ) * 1 := by gcongr
          _ = 12 * (Scales.mt I.P * ρ) := mul_one _)) (norm_nonneg _))
  have b2 : ‖cvrS (ρ⁻¹ • chartReading Φ (thetaCover I.D).val p - abxJ (E7.coord 0)) w‖ ≤
      ‖ρ⁻¹ • chartReading Φ (thetaCover I.D).val p - abxJ (E7.coord 0)‖ * ‖w‖ := by
    rw [cvrS_apply, norm_smul, sia_norm_e, mul_one, Real.norm_eq_abs]
    exact cvr_abs_alt1 _ w
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ 12 * (Scales.mt I.P * ρ) * ‖w‖ + ‖ρ⁻¹ • chartReading Φ (thetaCover I.D).val p - abxJ (E7.coord 0)‖ * ‖w‖ :=
        add_le_add b1 b2
    _ = _ := by ring


set_option maxHeartbeats 1600000 in
theorem hiC_phi_c3 (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (A K₂ N₀ : ℝ), 1 ≤ A ∧ 0 ≤ K₂ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ (ρ : ℝ), 0 < ρ → Scales.mt (Is N).P * ρ ≤ 1 / 2 →
      ∀ R : ℝ, 1 ≤ R → ∀ (c : BulkCover (Is N).D) {r : ℝ}, 0 < r → r ≤ 1 →
      ContMDiffOn 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (bulkChartUp (Is N) c ρ) (ball 0 r) →
      (∀ y ∈ ball (0 : E7) r, ∀ τ ∈ Icc (0 : ℝ) 1,
        (τ, c) ∈ TauCeti.flowDomain (hVec (Is N) (ρ • v16 y))) →
      (∀ p ∈ ball (0 : E7) r, toE6 (bulkProj (Is N).D (bulkChartUp (Is N) c ρ p)) =
        abxBase (Is N).P ρ (toE6 (bulkProj (Is N).D c)) p) →
      (∀ q ∈ ball (0 : E7) r, (Is N).P.LT / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT
        (toE6.symm (abxBase (Is N).P ρ (toE6 (bulkProj (Is N).D c)) q))) →
      (∀ q ∈ ball (0 : E7) r, ρ / (2 * R) ≤ varrho (Is N).P
        (toE6.symm (abxBase (Is N).P ρ (toE6 (bulkProj (Is N).D c)) q))) →
      K₂ * (R ^ 3 * (Scales.mt (Is N).P * ρ + Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) * R)) ≤ 1 →
      ContDiffOn ℝ 3 (fun p => ρ⁻¹ ^ 3 • chartReading (bulkChartUp (Is N) c ρ) (phiAdd (Is N)) p) (ball 0 r) ∧
      (∀ x ∈ ball (0 : E7) r, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j
        (fun p => ρ⁻¹ ^ 3 • chartReading (bulkChartUp (Is N) c ρ) (phiAdd (Is N)) p) x‖ ≤ A) ∧
      (∀ x ∈ ball (0 : E7) r, IsPositive (ρ⁻¹ ^ 3 • chartReading (bulkChartUp (Is N) c ρ) (phiAdd (Is N)) x) ∧
        ∀ v : E7, A⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (ρ⁻¹ ^ 3 • chartReading (bulkChartUp (Is N) c ρ) (phiAdd (Is N)) x) v‖ ^ 2) := by
  obtain ⟨δ₁, hδ₁, hposb⟩ := exists_ball_positive
  set δ : ℝ := δ₁ / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hposc : ∀ c ∈ closedBall (1 : Fin 4 → ℝ) δ, IsPositive (stdForm c) := fun c hc =>
    hposb c (closedBall_subset_ball (by linarith) hc)
  obtain ⟨Kθ, Nθ, hKθ, hθ⟩ := hiB_theta_close hI hF
  obtain ⟨Kc, Nc, hKc, hc⟩ := hiB_cF_jets hI
  obtain ⟨Ne, hε⟩ := bt_eps_small hI 1 one_pos
  have hKS : IsCompact (stdForm '' closedBall (1 : Fin 4 → ℝ) δ) :=
    (isCompact_closedBall _ _).image contDiff_stdForm.continuous
  obtain ⟨lam, hlam, hmet⟩ := cvr_metric_lower hKS (by rintro _ ⟨c, hc, rfl⟩; exact hposc c hc)
  set KX : Set ((E7 →L[ℝ] E7) × ((E7 [⋀^Fin 1]→L[ℝ] ℝ) × (Fin 4 → ℝ))) :=
    closedBall (0 : E7 →L[ℝ] E7) 9 ×ˢ (closedBall (0 : E7 [⋀^Fin 1]→L[ℝ] ℝ) 2 ×ˢ
      closedBall (1 : Fin 4 → ℝ) δ) with hKXdef
  have hKX : IsCompact KX :=
    (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  set g : (E7 →L[ℝ] E7) × ((E7 [⋀^Fin 1]→L[ℝ] ℝ) × (Fin 4 → ℝ)) → Alt 3 :=
    fun z => pullAlt (z.1 + cvrS z.2.1) (stdForm z.2.2) with hgdef
  have hg : ContDiff ℝ ∞ g :=
    (csn_contDiff_pullAlt_joint 3).comp ((contDiff_fst.add (cvrS.contDiff.comp (contDiff_fst.comp contDiff_snd))).prodMk
      (contDiff_stdForm.comp (contDiff_snd.comp contDiff_snd)))
  obtain ⟨Cg, hCg0, hCg⟩ := cvr_comp3 hg hKX
  set D : ℝ := 9 with hD
  have hD1 : 1 ≤ D := by rw [hD]; norm_num
  have hlam' : 0 < 4 / lam := by positivity
  set K₂ : ℝ := 2 * (12 + Kθ) + Kc + Kc / δ with hK₂
  have hK₂0 : 0 ≤ K₂ := by positivity
  refine ⟨max (max (Cg * D ^ 3) (4 / lam)) 1, K₂, max (max Nθ Nc) Ne, le_max_right _ _, hK₂0,
    fun N hN ρ hρ hmρ R hR c r hr0 hr1 hΦM hdom hG hrm hvr hsm => ?_⟩
  have hNθ : Nθ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hNc : Nc ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hNe : Ne ≤ N := (le_max_right _ _).trans hN
  obtain ⟨hε0, hε3, hE1⟩ := hε N hNe
  set P := (Is N).P with hP
  set u : E6 := toE6 (bulkProj (Is N).D c) with hu
  set U : Set E7 := ball 0 r with hUdef
  have hn2 : ∀ p ∈ U, ‖p‖ ≤ r := fun p hp => (mem_ball_zero_iff.1 hp).le
  have hq1 : ∀ q ∈ U, ‖q‖ ≤ 1 := fun p hp => (hn2 p hp).trans hr1
  obtain ⟨hℓsm, hℓj⟩ := hθ N hNθ ρ hρ hmρ R hR c hr0 hr1 hΦM hdom hG hrm hvr
  obtain ⟨hcsm, hcn, hcj⟩ := hc N hNc ρ hρ hmρ R hR u isOpen_ball hq1 hrm hvr
  set Φ : E7 → BulkCover (Is N).D := bulkChartUp (Is N) c ρ with hΦ
  have hΦsm : ∀ p ∈ U, ContMDiffAt 𝓘₇ 𝓘₇ ∞ Φ p := fun p hp =>
    (hΦM p hp).contMDiffAt (isOpen_ball.mem_nhds hp)
  set m := Scales.mt P with hm
  have hm0 : 0 ≤ m := abx_mt_nonneg P
  set E := Scales.ε P * Real.log (1 / Scales.ε P) with hE
  have hE0 : 0 ≤ E := by
    refine mul_nonneg hε0.le (Real.log_nonneg ?_)
    rw [le_div_iff₀ hε0]; linarith
  set B := R ^ 3 * (m * ρ + E * R) with hB
  have hR3 : 1 ≤ R ^ 3 := one_le_pow₀ hR
  have hmρ0 : 0 ≤ m * ρ := mul_nonneg hm0 hρ.le
  have hR30 : 0 ≤ R ^ 3 := by positivity
  have hBexp : B = R ^ 3 * (m * ρ) + R ^ 3 * (E * R) := by rw [hB]; ring
  have hERn : 0 ≤ R ^ 3 * (E * R) := by positivity
  have hmRn : 0 ≤ R ^ 3 * (m * ρ) := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hBm : m * ρ ≤ B := by
    rw [hBexp]
    have : m * ρ ≤ R ^ 3 * (m * ρ) := le_mul_of_one_le_left hmρ0 hR3
    linarith
  have hRE : R ^ 3 * E ≤ B := by
    rw [hBexp]
    have : R ^ 3 * E ≤ R ^ 3 * (E * R) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hE0 hR) hR30
    linarith
  have hBE : E ≤ B := by
    have : E ≤ R ^ 3 * E := le_mul_of_one_le_left hE0 hR3
    linarith
  have hKd : 0 ≤ Kc / δ := div_nonneg hKc hδ0.le
  have hKθK : Kθ ≤ K₂ := by rw [hK₂]; linarith
  have hKcK : Kc ≤ K₂ := by rw [hK₂]; linarith
  have hKdK : Kc / δ ≤ K₂ := by rw [hK₂]; linarith
  have hKθB : Kθ * B ≤ 1 := by
    have : Kθ * B ≤ K₂ * B := mul_le_mul_of_nonneg_right hKθK hB0
    linarith
  have hKcB : Kc * B ≤ 1 := by
    have : Kc * B ≤ K₂ * B := mul_le_mul_of_nonneg_right hKcK hB0
    linarith
  have hKcδ : Kc * B ≤ δ := by
    have h1 : Kc / δ * B ≤ K₂ * B := mul_le_mul_of_nonneg_right hKdK hB0
    have h2 : Kc * B = δ * (Kc / δ * B) := by field_simp
    have h3 : Kc / δ * B ≤ 1 := by linarith
    rw [h2]; nlinarith
  have hLB : (12 + Kθ) * B ≤ 1 / 2 := by
    have h1 : 2 * (12 + Kθ) * B ≤ K₂ * B :=
      mul_le_mul_of_nonneg_right (by rw [hK₂]; linarith) hB0
    nlinarith
  set ℓ : E7 → (E7 [⋀^Fin 1]→L[ℝ] ℝ) := fun p => ρ⁻¹ • chartReading Φ (thetaCover (Is N).D).val p with hℓ
  set ℓ₀ : E7 [⋀^Fin 1]→L[ℝ] ℝ := abxJ (E7.coord 0) with hℓ₀
  set cc : E7 → (Fin 4 → ℝ) := fun p => c6 P (abxBase P ρ u p) with hcc
  set Λh : E7 → (E7 →L[ℝ] E7) := fun p => ρ⁻¹ • abxLam P ρ p with hΛh
  have hΛc : ContDiff ℝ ∞ Λh := (abxLam_contDiff P ρ).const_smul ρ⁻¹
  set a : E7 → (E7 →L[ℝ] E7) × ((E7 [⋀^Fin 1]→L[ℝ] ℝ) × (Fin 4 → ℝ)) := fun p => (Λh p, (ℓ p, cc p)) with ha
  have hrepr : ∀ x ∈ U, ρ⁻¹ ^ 3 • chartReading Φ (phiAdd (Is N)) x = g (a x) := by
    intro x hx
    rw [← cn_psi_eq (Is N) Φ hρ x, hG x hx, cvr_Lam_eq (Is N) Φ isOpen_ball hΦsm ρ u hG hx]
  have hcb : ∀ x ∈ U, cc x ∈ closedBall (1 : Fin 4 → ℝ) δ := fun x hx => by
    rw [mem_closedBall_iff_norm]
    refine (hcn x hx).trans ?_
    calc Kc * E ≤ Kc * B := by gcongr
      _ ≤ δ := hKcδ
  have hℓb : ∀ x ∈ U, ‖ℓ x - ℓ₀‖ ≤ Kθ * B := by
    intro x hx
    have := hℓj x hx 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero] at this
    calc ‖ℓ x - ℓ₀‖ ≤ Kθ * R ^ 3 * (m * ρ + E * R) := this
      _ = Kθ * B := by rw [hB]; ring
  have haU : ContDiffOn ℝ 3 a U :=
    (hΛc.contDiffOn.of_le (by norm_cast)).prodMk (hℓsm.prodMk (hcsm.of_le (by norm_cast)))
  have haK : ∀ y ∈ U, a y ∈ KX := by
    intro y hy
    refine ⟨mem_closedBall_zero_iff.2 (cvr_lamh_jets P hρ hmρ (hq1 y hy)).1, ?_, hcb y hy⟩
    rw [mem_closedBall_zero_iff]
    have h2 : ‖ℓ y‖ ≤ ‖ℓ₀‖ + ‖ℓ y - ℓ₀‖ := by
      calc ‖ℓ y‖ = ‖ℓ₀ + (ℓ y - ℓ₀)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    rw [hℓ₀, abxJ_norm] at h2
    have := abk_coord0_norm
    linarith [hℓb y hy]
  have hDa : ∀ x ∈ U, ∀ i, 1 ≤ i → i ≤ 3 → ‖iteratedFDeriv ℝ i a x‖ ≤ D := by
    intro x hx i h1 h3
    have hi : (i : ℕ∞ω) ≤ 3 := by exact_mod_cast h3
    have hΛi : ContDiffAt ℝ i Λh x := hΛc.contDiffAt.of_le (by exact_mod_cast le_top)
    have hℓi : ContDiffAt ℝ i ℓ x := (hℓsm.contDiffAt (isOpen_ball.mem_nhds hx)).of_le hi
    have hci : ContDiffAt ℝ i cc x := ((hcsm.contDiffAt (isOpen_ball.mem_nhds hx))).of_le (by exact_mod_cast le_top)
    have e1 := cvr_iter_prod hΛi (hℓi.prodMk hci)
    have e2 := cvr_iter_prod hℓi hci
    have b1 := (cvr_lamh_jets P hρ hmρ (hq1 x hx)).2 i h1 h3
    have b2 := hℓj x hx i h3
    have b3 := hcj x hx i h1 h3
    have ec : iteratedFDeriv ℝ i (fun q => ℓ q - ℓ₀) x = iteratedFDeriv ℝ i ℓ x :=
      hiC_iter_sub_const (by omega) hℓi ℓ₀
    rw [ec] at b2
    have b2' : ‖iteratedFDeriv ℝ i ℓ x‖ ≤ 1 := b2.trans (by
      calc Kθ * R ^ 3 * (m * ρ + E * R) = Kθ * B := by rw [hB]; ring
        _ ≤ 1 := hKθB)
    have b3' : ‖iteratedFDeriv ℝ i cc x‖ ≤ 1 := b3.trans (by
      calc Kc * R ^ 3 * E = Kc * (R ^ 3 * E) := by ring
        _ ≤ Kc * B := by gcongr
        _ ≤ 1 := hKcB)
    calc ‖iteratedFDeriv ℝ i a x‖ ≤ ‖iteratedFDeriv ℝ i Λh x‖ + ‖iteratedFDeriv ℝ i (fun y => (ℓ y, cc y)) x‖ := e1
      _ ≤ ‖iteratedFDeriv ℝ i Λh x‖ + (‖iteratedFDeriv ℝ i ℓ x‖ + ‖iteratedFDeriv ℝ i cc x‖) := by gcongr
      _ ≤ 6 + (1 + 1) := by gcongr
      _ ≤ D := by rw [hD]; norm_num
  refine ⟨?_, fun x hx j hj => ?_, fun x hx => ?_⟩
  · exact ((hg.contDiffOn.of_le (by norm_cast)).comp haU (fun _ _ => mem_univ _)).congr
      (fun x hx => hrepr x hx)
  · have hres := hCg isOpen_ball haU haK hD1 x hx (hDa x hx) j hj
    have hev : (fun p => ρ⁻¹ ^ 3 • chartReading Φ (phiAdd (Is N)) p) =ᶠ[nhds x] fun y => g (a y) := by
      filter_upwards [isOpen_ball.mem_nhds hx] with p hp using hrepr p hp
    rw [(hev.iteratedFDeriv ℝ j).self_of_nhds]
    exact hres.trans ((le_max_left _ _).trans (le_max_left _ _))
  · have hnearL : ∀ w, ‖Lam (Is N) Φ ρ x w - w‖ ≤ 1 / 2 * ‖w‖ := by
      intro w
      refine (hiC_Lam_near (Is N) Φ isOpen_ball hΦsm hρ u hG hx (hq1 x hx) w).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have := hℓb x hx
      show 12 * (m * ρ) + ‖ℓ x - ℓ₀‖ ≤ 1 / 2
      nlinarith
    have hcl : cc x = c6 P (toE6 (bulkProj (Is N).D (Φ x))) := by rw [hG x hx]
    have e : ρ⁻¹ ^ 3 • chartReading Φ (phiAdd (Is N)) x = pullAlt (Lam (Is N) Φ ρ x) (stdForm (cc x)) := by
      rw [hcl]; exact (cn_psi_eq (Is N) Φ hρ x).symm
    rw [e]
    refine ⟨hiC_pos_of_near (hposc _ (hcb x hx)) _ hnearL, fun w => ?_⟩
    have hm' := hmet (stdForm (cc x)) ⟨cc x, hcb x hx, rfl⟩ (Lam (Is N) Φ ρ x) hnearL w
    refine le_trans ?_ hm'
    have hA : 4 / lam ≤ max (max (Cg * D ^ 3) (4 / lam)) 1 := (le_max_right _ _).trans (le_max_left _ _)
    have hApos : 0 < max (max (Cg * D ^ 3) (4 / lam)) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have : (max (max (Cg * D ^ 3) (4 / lam)) 1)⁻¹ ≤ lam / 4 := by
      rw [inv_le_comm₀ hApos (by positivity)]
      calc (lam / 4)⁻¹ = 4 / lam := by field_simp
        _ ≤ _ := hA
    exact mul_le_mul_of_nonneg_right this (by positivity)

end Approx
end EinsteinSmallDiameter
