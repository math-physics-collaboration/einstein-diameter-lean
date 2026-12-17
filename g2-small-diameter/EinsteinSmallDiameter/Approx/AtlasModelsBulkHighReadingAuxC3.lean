import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighReadingAuxC2
import EinsteinSmallDiameter.Approx.ReducedFarRed

/-!
# Reading lemmas, L6 part 3: closeness of the kernel readings to `kbStd`

* `hiC_holder1_zero`: `C^{1,0}` norm from `C¹` sup bounds.
* `hiC_kern_eq`: `ρ⁻³ (k_a∘Φ)^*-reading = pullAlt (Lam) (s8cK a)`.
* `hiC_kern_close`: `‖ρ⁻³(Φ^*k_a) − kbStd a‖_{C^{1,0}(B(0,r))} ≤ K R³ (m̃ρ + E R)` when `K₂ R³(...) ≤ 1`.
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

/-- `C^{1,0}` norm of a function with `‖f‖ ≤ b0`, `‖Df‖ ≤ b1` on a set. -/
theorem hiC_holder1_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E7 → F} {s : Set E7}
    {b0 b1 : ℝ}
    (h0 : ∀ x ∈ s, ‖f x‖ ≤ b0) (h1 : ∀ x ∈ s, ‖fderiv ℝ f x‖ ≤ b1) :
    holderENormOn 1 0 s f ≤ ENNReal.ofReal b0 + ENNReal.ofReal b1 + ENNReal.ofReal (2 * b1) := by
  refine holderENormOn_one_le_of_bounds (a := b0) (b := b1) (L := 2 * b1) h0 h1 ?_
  by_cases hne : s.Nonempty
  · obtain ⟨x, hx⟩ := hne
    have hb1 : 0 ≤ b1 := (norm_nonneg (fderiv ℝ f x)).trans (h1 x hx)
    refine holderOnWith_of_dist_le' fun p hp q hq => ?_
    rw [Real.coe_toNNReal _ (by positivity)]
    simp only [NNReal.coe_zero, Real.rpow_zero, mul_one]
    rw [dist_eq_norm]
    calc ‖fderiv ℝ f p - fderiv ℝ f q‖ ≤ ‖fderiv ℝ f p‖ + ‖fderiv ℝ f q‖ := norm_sub_le _ _
      _ ≤ b1 + b1 := add_le_add (h1 p hp) (h1 q hq)
      _ = 2 * b1 := by ring
  · rw [not_nonempty_iff_eq_empty.1 hne]
    exact holderOnWith_empty _ _ _

/-- The reading of `k_a` in the chart is `ρ³ Lam^* k_a^std`. -/
theorem hiC_kern_eq (I : ConstructionInput) (Φ : E7 → BulkCover I.D) {ρ : ℝ} (hρ : 0 < ρ) (a : Fin 7) (p : E7) :
    ρ⁻¹ ^ 3 • (kForm I a (Φ p)).compContinuousLinearMap (dPhi Φ p) = pullAlt (Lam I Φ ρ p) (s8cK a) := by
  rw [rfr_kForm]
  have : (pullAlt (cofr I (Φ p)) (s8cK a)).compContinuousLinearMap (dPhi Φ p) =
      pullAlt ((cofr I (Φ p)).comp (dPhi Φ p)) (s8cK a) := by
    ext v; rfl
  rw [this, show Lam I Φ ρ p = ρ⁻¹ • (cofr I (Φ p)).comp (dPhi Φ p) from rfl, cn_pullAlt_scalar]

set_option maxHeartbeats 1600000 in
/-- **L6, the kernel-form closeness.** `K₂ B ≤ 1 → ‖ρ⁻³Φ^*k_a − kbStd a‖_{C^{1,0}(B(0,r))} ≤ K B`, `B = R³(m̃ρ + E R)`. -/
theorem hiC_kern_close (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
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
      ∀ a : Fin 7, ContDiffOn ℝ 2 (fun p => ρ⁻¹ ^ 3 • (kForm (Is N) a (bulkChartUp (Is N) c ρ p)).compContinuousLinearMap (dPhi (bulkChartUp (Is N) c ρ) p) - kbStd a) (ball 0 r) ∧
        (∀ x ∈ ball (0 : E7) r, ‖(fun p => ρ⁻¹ ^ 3 • (kForm (Is N) a (bulkChartUp (Is N) c ρ p)).compContinuousLinearMap (dPhi (bulkChartUp (Is N) c ρ) p) - kbStd a) x‖ ≤ K * (R ^ 3 * (Scales.mt (Is N).P * ρ + Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) * R))) ∧
        (∀ x ∈ ball (0 : E7) r, ‖fderiv ℝ (fun p => ρ⁻¹ ^ 3 • (kForm (Is N) a (bulkChartUp (Is N) c ρ p)).compContinuousLinearMap (dPhi (bulkChartUp (Is N) c ρ) p) - kbStd a) x‖ ≤ K * (R ^ 3 * (Scales.mt (Is N).P * ρ + Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) * R))) ∧
        (∀ x ∈ ball (0 : E7) r, ‖fderiv ℝ (fderiv ℝ (fun p => ρ⁻¹ ^ 3 • (kForm (Is N) a (bulkChartUp (Is N) c ρ p)).compContinuousLinearMap (dPhi (bulkChartUp (Is N) c ρ) p) - kbStd a)) x‖ ≤ K * (R ^ 3 * (Scales.mt (Is N).P * ρ + Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) * R))) := by
  obtain ⟨Kθ, Nθ, hKθ, hθ⟩ := hiB_theta_close hI hF
  obtain ⟨Ne, hε⟩ := bt_eps_small hI 1 one_pos
  set X : Type := (E7 →L[ℝ] E7) × (E7 [⋀^Fin 1]→L[ℝ] ℝ) with hXdef
  set g : Fin 7 → X → Alt 3 := fun a z => pullAlt (ContinuousLinearMap.id ℝ E7 + z.1 + cvrS z.2) (s8cK a) with hgdef
  have hg : ∀ a, ContDiff ℝ ∞ (g a) := fun a =>
    (csn_contDiff_pullAlt_joint 3).comp (((contDiff_const.add contDiff_fst).add (cvrS.contDiff.comp contDiff_snd)).prodMk
      contDiff_const)
  have hex : ∀ a, ∃ C : ℝ, 0 ≤ C ∧ ∀ {U : Set E7}, IsOpen U → ∀ {a' : E7 → X}, ContDiffOn ℝ 2 a' U → ∀ {η : ℝ}, 0 ≤ η → η ≤ 1 →
      (∀ x ∈ U, ‖a' x - 0‖ ≤ η) → (∀ x ∈ U, ‖fderiv ℝ a' x‖ ≤ η) → (∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ a') x‖ ≤ η) →
      ContDiffOn ℝ 2 (fun x => g a (a' x) - g a 0) U ∧
      (∀ x ∈ U, ‖g a (a' x) - g a 0‖ ≤ C * η) ∧ (∀ x ∈ U, ‖fderiv ℝ (fun x => g a (a' x) - g a 0) x‖ ≤ C * η) ∧
      (∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ (fun x => g a (a' x) - g a 0)) x‖ ≤ C * η) :=
    fun a => hiC_comp_small (hg a) (0 : X)
  choose C hC0 hC using hex
  set Cs : ℝ := ∑ a, C a with hCs
  have hCs0 : 0 ≤ Cs := Finset.sum_nonneg fun a _ => hC0 a
  have hCle : ∀ a, C a ≤ Cs := fun a => Finset.single_le_sum (f := C) (fun a _ => hC0 a) (Finset.mem_univ a)
  refine ⟨Cs * (12 + Kθ), 12 + Kθ, max Nθ Ne, by positivity, by positivity,
    fun N hN ρ hρ hmρ R hR c r hr0 hr1 hΦM hdom hG hrm hvr hsm a => ?_⟩
  have hNθ : Nθ ≤ N := (le_max_left _ _).trans hN
  have hNe : Ne ≤ N := (le_max_right _ _).trans hN
  obtain ⟨hε0, hε3, hE1⟩ := hε N hNe
  set P := (Is N).P with hP
  set u : E6 := toE6 (bulkProj (Is N).D c) with hu
  set U : Set E7 := ball 0 r with hUdef
  have hn2 : ∀ p ∈ U, ‖p‖ ≤ r := fun p hp => (mem_ball_zero_iff.1 hp).le
  have hq1 : ∀ q ∈ U, ‖q‖ ≤ 1 := fun p hp => (hn2 p hp).trans hr1
  obtain ⟨hℓsm, hℓj⟩ := hθ N hNθ ρ hρ hmρ R hR c hr0 hr1 hΦM hdom hG hrm hvr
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
  set η : ℝ := (12 + Kθ) * B with hη
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 := hsm
  set ℓ : E7 → (E7 [⋀^Fin 1]→L[ℝ] ℝ) := fun p => ρ⁻¹ • chartReading Φ (thetaCover (Is N).D).val p with hℓ
  set ℓ₀ : E7 [⋀^Fin 1]→L[ℝ] ℝ := abxJ (E7.coord 0) with hℓ₀
  set Λh : E7 → (E7 →L[ℝ] E7) := fun p => ρ⁻¹ • abxLam P ρ p with hΛh
  have hΛc : ContDiff ℝ ∞ Λh := (abxLam_contDiff P ρ).const_smul ρ⁻¹
  set Λ0c : E7 →L[ℝ] E7 := ContinuousLinearMap.id ℝ E7 - cvrS ℓ₀ with hΛ0c
  have hΛ0 : Λh 0 = Λ0c := eq_sub_of_add_eq (hiC_lam0 P hρ)
  set z : E7 → X := fun p => (Λh p - Λ0c, ℓ p - ℓ₀) with hz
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
  have hz0 : ∀ p ∈ U, ‖z p - 0‖ ≤ η := by
    intro p hp
    have h1 := hΛz0 p hp
    have h2 := hℓz0 p hp
    have hKB : 0 ≤ Kθ * B := by positivity
    rw [sub_zero]
    show max _ _ ≤ η
    refine max_le (by rw [hη]; nlinarith) (by rw [hη]; nlinarith)
  have hℓd : ∀ p ∈ U, ContDiffAt ℝ 3 (fun q => ℓ q - ℓ₀) p := fun p hp =>
    ((hℓsm.contDiffAt (isOpen_ball.mem_nhds hp)).sub contDiffAt_const)
  have hΛd : ContDiff ℝ ∞ (fun q => Λh q - Λ0c) := hΛc.sub contDiff_const
  have hzi : ∀ i : ℕ, 1 ≤ i → i ≤ 2 → ∀ p ∈ U, ‖iteratedFDeriv ℝ i z p‖ ≤
      ‖iteratedFDeriv ℝ i (fun q => Λh q - Λ0c) p‖ + Kθ * B := by
    intro i h1 h2 p hp
    have hi3 : (i : ℕ∞ω) ≤ 3 := by exact_mod_cast (h2.trans (by norm_num))
    have hΛi : ContDiffAt ℝ i (fun q => Λh q - Λ0c) p := hΛd.contDiffAt.of_le (by exact_mod_cast le_top)
    have hℓi : ContDiffAt ℝ i (fun q => ℓ q - ℓ₀) p := (hℓd p hp).of_le hi3
    have e1 := cvr_iter_prod hΛi hℓi
    have b2 := hℓj p hp i (h2.trans (by norm_num))
    have b2' : ‖iteratedFDeriv ℝ i (fun q => ℓ q - ℓ₀) p‖ ≤ Kθ * B := by
      refine b2.trans (le_of_eq ?_); rw [hB]; ring
    exact e1.trans (by linarith)
  have hz1 : ∀ p ∈ U, ‖fderiv ℝ z p‖ ≤ η := by
    intro p hp
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
    refine (hzi 1 le_rfl (by norm_num) p hp).trans ?_
    have := (hiC_lamh_jets P hρ Λ0c p).1
    show _ ≤ (12 + Kθ) * B
    have h12 : ‖iteratedFDeriv ℝ 1 (fun q => Λh q - Λ0c) p‖ ≤ 12 * B := this.trans (by linarith)
    nlinarith
  have hz2 : ∀ p ∈ U, ‖fderiv ℝ (fderiv ℝ z) p‖ ≤ η := by
    intro p hp
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
    refine (hzi 2 (by norm_num) le_rfl p hp).trans ?_
    have h0 := (hiC_lamh_jets P hρ Λ0c p).2
    show _ ≤ (12 + Kθ) * B
    have : iteratedFDeriv ℝ 2 (fun q => Λh q - Λ0c) p = 0 := h0
    rw [this, norm_zero]
    nlinarith
  have hzc : ContDiffOn ℝ 2 z U := by
    refine ((hΛd.contDiffOn.of_le (by norm_cast))).prodMk ((hℓsm.sub contDiffOn_const).of_le (by norm_cast))
  have hrepr : ∀ x ∈ U, ρ⁻¹ ^ 3 • (kForm (Is N) a (Φ x)).compContinuousLinearMap (dPhi Φ x) = g a (z x) := by
    intro x hx
    rw [hiC_kern_eq (Is N) Φ hρ a x, cvr_Lam_eq (Is N) Φ isOpen_ball hΦsm ρ u hG hx]
    show _ = pullAlt (ContinuousLinearMap.id ℝ E7 + (Λh x - Λ0c) + cvrS (ℓ x - ℓ₀)) (s8cK a)
    congr 1
    rw [map_sub]
    show ρ⁻¹ • abxLam P ρ x + cvrS (ρ⁻¹ • chartReading Φ (thetaCover (Is N).D).val x) =
      ContinuousLinearMap.id ℝ E7 + (ρ⁻¹ • abxLam P ρ x - (ContinuousLinearMap.id ℝ E7 - cvrS ℓ₀)) +
        (cvrS (ρ⁻¹ • chartReading Φ (thetaCover (Is N).D).val x) - cvrS ℓ₀)
    abel
  have hg0 : g a 0 = kbStd a := by
    show pullAlt (ContinuousLinearMap.id ℝ E7 + (0 : E7 →L[ℝ] E7) + cvrS (0 : E7 [⋀^Fin 1]→L[ℝ] ℝ)) (s8cK a) = kbStd a
    rw [add_zero, map_zero, add_zero, pullAlt_id]
    fin_cases a <;> rfl
  obtain ⟨hcd, f0, f1, f2⟩ := hC a isOpen_ball hzc hη0 hη1 hz0 hz1 hz2
  have hfeq : ∀ x ∈ U, ρ⁻¹ ^ 3 • (kForm (Is N) a (Φ x)).compContinuousLinearMap (dPhi Φ x) - kbStd a =
      g a (z x) - g a 0 := by
    intro x hx
    rw [hrepr x hx, hg0]
  have hCa := hCle a
  have hCa0 := hC0 a
  have hfe : ∀ x ∈ U, (fun p => ρ⁻¹ ^ 3 • (kForm (Is N) a (Φ p)).compContinuousLinearMap (dPhi Φ p) - kbStd a) =ᶠ[nhds x]
      fun p => g a (z p) - g a 0 := fun x hx => by
    filter_upwards [isOpen_ball.mem_nhds hx] with p hp using hfeq p hp
  have hCη : ∀ y : ℝ, y = C a * η → y ≤ (Cs * (12 + Kθ)) * B := by
    intro y hy
    calc y = C a * η := hy
      _ ≤ Cs * η := mul_le_mul_of_nonneg_right hCa hη0
      _ = (Cs * (12 + Kθ)) * B := by rw [hη]; ring
  refine ⟨hcd.congr hfeq, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · beta_reduce; rw [hfeq x hx]; exact (f0 x hx).trans (hCη _ rfl)
  · rw [(hfe x hx).fderiv_eq]; exact (f1 x hx).trans (hCη _ rfl)
  · rw [(hfe x hx).fderiv.fderiv_eq]; exact (f2 x hx).trans (hCη _ rfl)

end Approx
end EinsteinSmallDiameter
