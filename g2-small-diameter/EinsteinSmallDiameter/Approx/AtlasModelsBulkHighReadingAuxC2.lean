import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighReadingAuxC1
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighReadingAuxB4
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighReadingAuxB3
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighReadingAuxB2
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighReadingAuxB1
import EinsteinSmallDiameter.Approx.AtlasBulkCoverAux8

/-!
# Reading lemmas, L6 part 2: closeness of `ρ⁻³Φ^*φ_add` to `φ₀ = stdPhi`

* `hiC_lam0`: `ρ⁻¹ abxLam P ρ 0 + cvrS (abxJ coord₀) = id` (the model coframe is the identity).
* `hiC_phi_close`: from the closeness of the readings of `θ̃`, `c_F` (L3, L4) and the affine `ρ⁻¹ abxLam`, the `C^{1,1/2}` norm of
  `ρ⁻³Φ^*φ_add − stdPhi` on `B(0, r)`, `r ≤ 1`, is `≤ K R³ (m̃ρ + E R)` as soon as `K₂ R³(m̃ρ + E R) ≤ 1`.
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

theorem hiC_lam0 (P : Params) {ρ : ℝ} (hρ : 0 < ρ) :
    ρ⁻¹ • abxLam P ρ 0 + cvrS (abxJ (E7.coord 0)) = ContinuousLinearMap.id ℝ E7 := by
  refine ContinuousLinearMap.ext fun v => E7.ext fun i => ?_
  simp only [add_apply, smul_apply, E7.coord_add, E7.coord_smul,
    cvrS_apply, E7.coord_e, ContinuousLinearMap.id_apply]
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [abk_lam_coord0]
    simp [abxJ_apply]
  · have h := abx_E_affine P 1 ρ j 0 v
    rw [abxLam_coord]
    have hT : abxTE P 1 ρ j 0 v = 0 := by simp
    rw [hT, add_zero] at h
    have hC : abxCE 1 ρ j v = ρ * E7.coord j.succ v := by
      simp only [abxCE, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, abxV16_apply, smul_eq_mul]
      simp [v16]
    rw [hC] at h
    rw [one_mul] at h
    simp [Fin.succ_ne_zero, h]
    field_simp

/-- `ρ⁻¹ abxLam P ρ` is affine with `D = ρ⁻¹ D abxLam ≤ 12 m̃ ρ`. -/
theorem hiC_lamh_fd (P : Params) {ρ : ℝ} (hρ : 0 < ρ) (p : E7) :
    fderiv ℝ (fun q => ρ⁻¹ • abxLam P ρ q) p = ρ⁻¹ • fderiv ℝ (abxLam P ρ) 0 := by
  have hd : DifferentiableAt ℝ (abxLam P ρ) p := ((abxLam_contDiff P ρ).differentiable (by simp)) p
  show fderiv ℝ (ρ⁻¹ • abxLam P ρ) p = _
  rw [fderiv_const_smul hd, abk_lam_fderiv_const]

theorem hiC_lamh_fd_norm (P : Params) {ρ : ℝ} (hρ : 0 < ρ) (p : E7) :
    ‖fderiv ℝ (fun q => ρ⁻¹ • abxLam P ρ q) p‖ ≤ 12 * (Scales.mt P * ρ) := by
  rw [hiC_lamh_fd P hρ, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ)]
  have h := abk_lam_fderiv_norm P ρ 0
  calc ρ⁻¹ * ‖fderiv ℝ (abxLam P ρ) 0‖ ≤ ρ⁻¹ * (12 * (Scales.mt P * ρ ^ 2)) := by
        gcongr
    _ = 12 * (Scales.mt P * ρ) := by field_simp

/-- `‖ρ⁻¹ abxLam P ρ q − ρ⁻¹ abxLam P ρ 0‖ ≤ 12 m̃ ρ ‖q‖`. -/
theorem hiC_lamh_sub (P : Params) {ρ : ℝ} (hρ : 0 < ρ) (q : E7) :
    ‖ρ⁻¹ • abxLam P ρ q - ρ⁻¹ • abxLam P ρ 0‖ ≤ 12 * (Scales.mt P * ρ) * ‖q‖ := by
  have hd : ∀ x, DifferentiableAt ℝ (fun q => ρ⁻¹ • abxLam P ρ q) x := fun x =>
    (((abxLam_contDiff P ρ).const_smul ρ⁻¹).differentiable (by simp)) x
  have h := (convex_univ : Convex ℝ (Set.univ : Set E7)).norm_image_sub_le_of_norm_fderiv_le
    (f := fun q => ρ⁻¹ • abxLam P ρ q) (C := 12 * (Scales.mt P * ρ)) (fun x _ => hd x)
    (fun x _ => hiC_lamh_fd_norm P hρ x) (mem_univ 0) (mem_univ q)
  simpa using h

/-- The `C²` jets of the affine part. -/
theorem hiC_lamh_jets (P : Params) {ρ : ℝ} (hρ : 0 < ρ) (c : E7 →L[ℝ] E7) (x : E7) :
    ‖iteratedFDeriv ℝ 1 (fun q => ρ⁻¹ • abxLam P ρ q - c) x‖ ≤ 12 * (Scales.mt P * ρ) ∧
      iteratedFDeriv ℝ 2 (fun q => ρ⁻¹ • abxLam P ρ q - c) x = 0 := by
  have hfd : ∀ y, fderiv ℝ (fun q => ρ⁻¹ • abxLam P ρ q - c) y = ρ⁻¹ • fderiv ℝ (abxLam P ρ) 0 := by
    intro y
    have hd : DifferentiableAt ℝ (fun q => ρ⁻¹ • abxLam P ρ q) y :=
      (((abxLam_contDiff P ρ).const_smul ρ⁻¹).differentiable (by simp)) y
    rw [fderiv_sub_const, hiC_lamh_fd P hρ]
  refine ⟨?_, cvr_iter_affine (L := ρ⁻¹ • fderiv ℝ (abxLam P ρ) 0) hfd 0 x⟩
  rw [norm_iteratedFDeriv_one, hfd x, ← hiC_lamh_fd P hρ x]
  exact hiC_lamh_fd_norm P hρ x

theorem hiC_iter_sub_const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : E7 → V} {x : E7} {i : ℕ}
    (hi : i ≠ 0) (hf : ContDiffAt ℝ i f x) (c : V) :
    iteratedFDeriv ℝ i (fun q => f q - c) x = iteratedFDeriv ℝ i f x := by
  have h := iteratedFDeriv_sub_apply (𝕜 := ℝ) hf (contDiffAt_const (c := c))
  have h2 : iteratedFDeriv ℝ i (fun _ : E7 => c) x = 0 := by
    rw [iteratedFDeriv_const_of_ne hi]; rfl
  rw [h2, sub_zero] at h
  exact h

set_option maxHeartbeats 1600000 in
/-- **L6, the φ-reading closeness.** `K₂ B ≤ 1 → ‖ρ⁻³Φ^*φ_add − stdPhi‖_{C^{1,1/2}(B(0,r))} ≤ K B`, `B = R³(m̃ρ + E R)`. -/
theorem hiC_phi_close (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (K K₂ N₀ : ℝ), 0 ≤ K ∧ 0 ≤ K₂ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ (ρ : ℝ), 0 < ρ → Scales.mt (Is N).P * ρ ≤ 1 / 2 →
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
      ContDiffOn ℝ 2 (fun p => ρ⁻¹ ^ 3 • chartReading (bulkChartUp (Is N) c ρ) (phiAdd (Is N)) p - stdPhi) (ball 0 r) ∧
      (∀ x ∈ ball (0 : E7) r, ‖ρ⁻¹ ^ 3 • chartReading (bulkChartUp (Is N) c ρ) (phiAdd (Is N)) x - stdPhi‖ ≤
        K * (R ^ 3 * (Scales.mt (Is N).P * ρ + Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) * R))) ∧
      (∀ x ∈ ball (0 : E7) r, ‖fderiv ℝ (fun p => ρ⁻¹ ^ 3 • chartReading (bulkChartUp (Is N) c ρ) (phiAdd (Is N)) p - stdPhi) x‖ ≤
        K * (R ^ 3 * (Scales.mt (Is N).P * ρ + Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) * R))) ∧
      (∀ x ∈ ball (0 : E7) r, ‖fderiv ℝ (fderiv ℝ (fun p => ρ⁻¹ ^ 3 • chartReading (bulkChartUp (Is N) c ρ) (phiAdd (Is N)) p - stdPhi)) x‖ ≤
        K * (R ^ 3 * (Scales.mt (Is N).P * ρ + Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) * R))) := by
  obtain ⟨Kθ, Nθ, hKθ, hθ⟩ := hiB_theta_close hI hF
  obtain ⟨Kc, Nc, hKc, hc⟩ := hiB_cF_jets hI
  obtain ⟨Ne, hε⟩ := bt_eps_small hI 1 one_pos
  set X : Type := (E7 →L[ℝ] E7) × ((E7 [⋀^Fin 1]→L[ℝ] ℝ) × (Fin 4 → ℝ)) with hXdef
  set g : X → Alt 3 := fun z => pullAlt (z.1 + cvrS z.2.1) (stdForm z.2.2) with hgdef
  have hg : ContDiff ℝ ∞ g :=
    (csn_contDiff_pullAlt_joint 3).comp ((contDiff_fst.add (cvrS.contDiff.comp (contDiff_fst.comp contDiff_snd))).prodMk
      (contDiff_stdForm.comp (contDiff_snd.comp contDiff_snd)))
  set ℓ₀ : E7 [⋀^Fin 1]→L[ℝ] ℝ := abxJ (E7.coord 0) with hℓ₀
  set a₀ : X := (ContinuousLinearMap.id ℝ E7 - cvrS ℓ₀, (ℓ₀, (1 : Fin 4 → ℝ))) with ha₀
  set g' : X → Alt 3 := fun w => g (a₀ + w) with hg'
  have hg'c : ContDiff ℝ ∞ g' := hg.comp (contDiff_const.add contDiff_id)
  obtain ⟨C, hC0, hC⟩ := hiC_comp_small hg'c (0 : X)
  refine ⟨C * (12 + Kθ + Kc), 12 + Kθ + Kc, max (max Nθ Nc) Ne, by positivity, by positivity,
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
  have hB0 : 0 ≤ B := by positivity
  have hR30 : 0 ≤ R ^ 3 := by positivity
  have hBexp : B = R ^ 3 * (m * ρ) + R ^ 3 * (E * R) := by rw [hB]; ring
  have hERn : 0 ≤ R ^ 3 * (E * R) := by positivity
  have hmRn : 0 ≤ R ^ 3 * (m * ρ) := by positivity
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
  set η : ℝ := (12 + Kθ + Kc) * B with hη
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 := hsm
  set ℓ : E7 → (E7 [⋀^Fin 1]→L[ℝ] ℝ) := fun p => ρ⁻¹ • chartReading Φ (thetaCover (Is N).D).val p with hℓ
  set cc : E7 → (Fin 4 → ℝ) := fun p => c6 P (abxBase P ρ u p) with hcc
  set Λh : E7 → (E7 →L[ℝ] E7) := fun p => ρ⁻¹ • abxLam P ρ p with hΛh
  have hΛc : ContDiff ℝ ∞ Λh := (abxLam_contDiff P ρ).const_smul ρ⁻¹
  have hΛ0 : Λh 0 = ContinuousLinearMap.id ℝ E7 - cvrS ℓ₀ := by
    have := hiC_lam0 P hρ
    exact eq_sub_of_add_eq this
  set Λ0c : E7 →L[ℝ] E7 := ContinuousLinearMap.id ℝ E7 - cvrS ℓ₀ with hΛ0c
  set z : E7 → X := fun p => (Λh p - Λ0c, (ℓ p - ℓ₀, cc p - 1)) with hz
  -- the three components
  have hΛz0 : ∀ p ∈ U, ‖Λh p - Λ0c‖ ≤ 12 * B := by
    intro p hp
    have e : Λh p - Λ0c = ρ⁻¹ • abxLam P ρ p - ρ⁻¹ • abxLam P ρ 0 := by
      rw [show ρ⁻¹ • abxLam P ρ 0 = Λh 0 from rfl, hΛ0]
    rw [e]
    refine (hiC_lamh_sub P hρ p).trans ?_
    have h1 : ‖p‖ ≤ 1 := hq1 p hp
    calc 12 * (m * ρ) * ‖p‖ ≤ 12 * (m * ρ) * 1 := by gcongr
      _ ≤ 12 * B := by linarith
  have hℓz0 : ∀ p ∈ U, ‖ℓ p - ℓ₀‖ ≤ Kθ * B := by
    intro p hp
    have := hℓj p hp 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero] at this
    calc ‖ℓ p - ℓ₀‖ ≤ Kθ * R ^ 3 * (m * ρ + E * R) := this
      _ = Kθ * B := by rw [hB]; ring
  have hcz0 : ∀ p ∈ U, ‖cc p - 1‖ ≤ Kc * B := by
    intro p hp
    calc ‖cc p - 1‖ ≤ Kc * E := hcn p hp
      _ ≤ Kc * B := by gcongr
  have hz0 : ∀ p ∈ U, ‖z p‖ ≤ η := by
    intro p hp
    have h1 := hΛz0 p hp
    have h2 := hℓz0 p hp
    have h3 := hcz0 p hp
    have hKB : 0 ≤ Kθ * B := by positivity
    have hKB' : 0 ≤ Kc * B := by positivity
    show max _ (max _ _) ≤ η
    refine max_le (by rw [hη]; nlinarith) (max_le (by rw [hη]; nlinarith) (by rw [hη]; nlinarith))
  have hℓd : ∀ p ∈ U, ContDiffAt ℝ 3 (fun q => ℓ q - ℓ₀) p := fun p hp =>
    ((hℓsm.contDiffAt (isOpen_ball.mem_nhds hp)).sub contDiffAt_const)
  have hccd : ∀ p ∈ U, ContDiffAt ℝ ∞ (fun q => cc q - 1) p := fun p hp =>
    ((hcsm.contDiffAt (isOpen_ball.mem_nhds hp)).sub contDiffAt_const)
  have hΛd : ContDiff ℝ ∞ (fun q => Λh q - Λ0c) := hΛc.sub contDiff_const
  have hzi : ∀ i : ℕ, 1 ≤ i → i ≤ 2 → ∀ p ∈ U, ‖iteratedFDeriv ℝ i z p‖ ≤
      ‖iteratedFDeriv ℝ i (fun q => Λh q - Λ0c) p‖ + (Kθ * B + Kc * B) := by
    intro i h1 h2 p hp
    have hi3 : (i : ℕ∞ω) ≤ 3 := by exact_mod_cast (h2.trans (by norm_num))
    have hΛi : ContDiffAt ℝ i (fun q => Λh q - Λ0c) p := hΛd.contDiffAt.of_le (by exact_mod_cast le_top)
    have hℓi : ContDiffAt ℝ i (fun q => ℓ q - ℓ₀) p := (hℓd p hp).of_le hi3
    have hci : ContDiffAt ℝ i (fun q => cc q - 1) p := (hccd p hp).of_le (by exact_mod_cast le_top)
    have e1 := cvr_iter_prod hΛi (hℓi.prodMk hci)
    have e2 := cvr_iter_prod hℓi hci
    have b2 := hℓj p hp i (h2.trans (by norm_num))
    have b3 := hcj p hp i h1 (h2.trans (by norm_num))
    have ec := hiC_iter_sub_const (by omega : i ≠ 0) (hcsm.contDiffAt (isOpen_ball.mem_nhds hp) |>.of_le (by exact_mod_cast le_top)) (1 : Fin 4 → ℝ)
    have b2' : ‖iteratedFDeriv ℝ i (fun q => ℓ q - ℓ₀) p‖ ≤ Kθ * B := by
      refine b2.trans (le_of_eq ?_); rw [hB]; ring
    have b3' : ‖iteratedFDeriv ℝ i (fun q => cc q - 1) p‖ ≤ Kc * B := by
      rw [ec]
      refine b3.trans ?_
      calc Kc * R ^ 3 * E = Kc * (R ^ 3 * E) := by ring
        _ ≤ Kc * B := by gcongr
    calc ‖iteratedFDeriv ℝ i z p‖ ≤ ‖iteratedFDeriv ℝ i (fun q => Λh q - Λ0c) p‖ +
          ‖iteratedFDeriv ℝ i (fun y => (ℓ y - ℓ₀, cc y - 1)) p‖ := e1
      _ ≤ ‖iteratedFDeriv ℝ i (fun q => Λh q - Λ0c) p‖ + (‖iteratedFDeriv ℝ i (fun q => ℓ q - ℓ₀) p‖ +
          ‖iteratedFDeriv ℝ i (fun q => cc q - 1) p‖) := by gcongr
      _ ≤ _ := by linarith
  have hz1 : ∀ p ∈ U, ‖fderiv ℝ z p‖ ≤ η := by
    intro p hp
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
    refine (hzi 1 le_rfl (by norm_num) p hp).trans ?_
    have := (hiC_lamh_jets P hρ Λ0c p).1
    show _ ≤ (12 + Kθ + Kc) * B
    have h12 : ‖iteratedFDeriv ℝ 1 (fun q => Λh q - Λ0c) p‖ ≤ 12 * B := this.trans (by linarith)
    nlinarith
  have hz2 : ∀ p ∈ U, ‖fderiv ℝ (fderiv ℝ z) p‖ ≤ η := by
    intro p hp
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
    refine (hzi 2 (by norm_num) le_rfl p hp).trans ?_
    have h0 := (hiC_lamh_jets P hρ Λ0c p).2
    show _ ≤ (12 + Kθ + Kc) * B
    have : iteratedFDeriv ℝ 2 (fun q => Λh q - Λ0c) p = 0 := h0
    rw [this, norm_zero]
    nlinarith
  have hzc : ContDiffOn ℝ 2 z U := by
    refine ((hΛd.contDiffOn.of_le (by norm_cast))).prodMk
      (((hℓsm.sub contDiffOn_const).of_le (by norm_cast)).prodMk ((hcsm.sub contDiffOn_const).of_le (by norm_cast)))
  have hrepr : ∀ x ∈ U, ρ⁻¹ ^ 3 • chartReading Φ (phiAdd (Is N)) x = g (a₀ + z x) := by
    intro x hx
    have e : a₀ + z x = (Λh x, (ℓ x, cc x)) := by
      show (Λ0c + (Λh x - Λ0c), ℓ₀ + (ℓ x - ℓ₀), (1 : Fin 4 → ℝ) + (cc x - 1)) = _
      rw [add_sub_cancel, add_sub_cancel, add_sub_cancel]
    rw [e, ← cn_psi_eq (Is N) Φ hρ x, hG x hx, cvr_Lam_eq (Is N) Φ isOpen_ball hΦsm ρ u hG hx]
  have hg0 : g' 0 = stdPhi := by
    show g (a₀ + 0) = stdPhi
    rw [add_zero]
    show pullAlt ((ContinuousLinearMap.id ℝ E7 - cvrS ℓ₀) + cvrS ℓ₀) (stdForm (1 : Fin 4 → ℝ)) = stdPhi
    rw [sub_add_cancel, pullAlt_id]
    exact stdForm_one
  obtain ⟨hcd, f0, f1, f2⟩ := hC isOpen_ball hzc hη0 hη1 (fun x hx => by simpa using hz0 x hx) hz1 hz2
  have hfeq : ∀ x ∈ U, ρ⁻¹ ^ 3 • chartReading Φ (phiAdd (Is N)) x - stdPhi = g' (z x) - g' 0 := by
    intro x hx
    rw [hrepr x hx, hg0]
  have hfe : ∀ x ∈ U, (fun p => ρ⁻¹ ^ 3 • chartReading Φ (phiAdd (Is N)) p - stdPhi) =ᶠ[nhds x]
      fun p => g' (z p) - g' 0 := fun x hx => by
    filter_upwards [isOpen_ball.mem_nhds hx] with p hp using hfeq p hp
  have hKη : C * η = (C * (12 + Kθ + Kc)) * B := by rw [hη]; ring
  refine ⟨hcd.congr hfeq, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hfeq x hx, ← hKη]; exact f0 x hx
  · rw [(hfe x hx).fderiv_eq, ← hKη]; exact f1 x hx
  · rw [(hfe x hx).fderiv.fderiv_eq, ← hKη]; exact f2 x hx

end Approx
end EinsteinSmallDiameter

