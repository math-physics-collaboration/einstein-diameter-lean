import EinsteinSmallDiameter.Approx.AtlasBulkCoverAux7

/-!
# Bulk cover clause, auxiliary 8: the reading of `φ_add` in a general bulk exponential chart
(`cvr_phi_gen`): `C³` bound and metric lower bound of `ρ⁻³ Φ^*φ_add` on `B(0, r)`, `r ≤ cB`.
-/

open scoped ContDiff Manifold ENNReal NNReal Topology InnerProductSpace
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Curv RminLip BulkTorsion ChartNorm

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 1600000 in
theorem cvr_phi_gen (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (cB A N₀ : ℝ), 0 < cB ∧ 1 ≤ A ∧ ∀ N : ℕ, N₀ ≤ N → ∀ (ρ : ℝ), 0 < ρ → Scales.mt (Is N).P * ρ ≤ 1 / 2 →
      ∀ (c : BulkCover (Is N).D) {r : ℝ}, 0 < r → r ≤ cB →
      ContMDiffOn 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (bulkChartUp (Is N) c ρ) (ball 0 r) →
      (∀ y ∈ ball (0 : E7) r, ∀ τ : ℝ, |τ| < 3 →
        (τ, c) ∈ TauCeti.flowDomain (hVec (Is N) (ρ • v16 y))) →
      (∀ p ∈ ball (0 : E7) r, toE6 (bulkProj (Is N).D (bulkChartUp (Is N) c ρ p)) =
        abxBase (Is N).P ρ (toE6 (bulkProj (Is N).D c)) p) →
      (∀ q ∈ ball (0 : E7) r, (Is N).P.LT / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT
        (toE6.symm (abxBase (Is N).P ρ (toE6 (bulkProj (Is N).D c)) q))) →
      (∀ q ∈ ball (0 : E7) r, ρ / 2 ≤ varrho (Is N).P
        (toE6.symm (abxBase (Is N).P ρ (toE6 (bulkProj (Is N).D c)) q))) →
      (∀ x ∈ ball (0 : E7) r, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j
        (fun p => ρ⁻¹ ^ 3 • chartReading (bulkChartUp (Is N) c ρ) (phiAdd (Is N)) p) x‖ ≤ A) ∧
      (∀ x ∈ ball (0 : E7) r, ∀ v : E7, A⁻¹ * ‖v‖ ^ 2 ≤
        ‖frame (ρ⁻¹ ^ 3 • chartReading (bulkChartUp (Is N) c ρ) (phiAdd (Is N)) x) v‖ ^ 2) := by
  obtain ⟨δ₁, hδ₁, hposb⟩ := exists_ball_positive
  set δ : ℝ := δ₁ / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hposc : ∀ c ∈ closedBall (1 : Fin 4 → ℝ) δ, IsPositive (stdForm c) := fun c hc =>
    hposb c (closedBall_subset_ball (by linarith) hc)
  obtain ⟨Nn, hNn⟩ := cvr_cF_near hI hδ0
  obtain ⟨Kθ, Nθ, hKθ, hθ⟩ := cvr_theta_gen hI hF
  obtain ⟨Kc, Nc, hKc, hc⟩ := cvr_cF_gen hI hF
  have hKS : IsCompact (stdForm '' closedBall (1 : Fin 4 → ℝ) δ) :=
    (isCompact_closedBall _ _).image contDiff_stdForm.continuous
  obtain ⟨lam, hlam, hmet⟩ := cvr_metric_lower hKS (by rintro _ ⟨c, hc, rfl⟩; exact hposc c hc)
  set KX : Set ((E7 →L[ℝ] E7) × ((E7 [⋀^Fin 1]→L[ℝ] ℝ) × (Fin 4 → ℝ))) :=
    closedBall (0 : E7 →L[ℝ] E7) 9 ×ˢ (closedBall (0 : E7 [⋀^Fin 1]→L[ℝ] ℝ) (1 + 4 * Kθ) ×ˢ
      closedBall (1 : Fin 4 → ℝ) δ) with hKXdef
  have hKX : IsCompact KX :=
    (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  set g : (E7 →L[ℝ] E7) × ((E7 [⋀^Fin 1]→L[ℝ] ℝ) × (Fin 4 → ℝ)) → Alt 3 :=
    fun z => pullAlt (z.1 + cvrS z.2.1) (stdForm z.2.2) with hgdef
  have hg : ContDiff ℝ ∞ g :=
    (csn_contDiff_pullAlt_joint 3).comp ((contDiff_fst.add (cvrS.contDiff.comp (contDiff_fst.comp contDiff_snd))).prodMk
      (contDiff_stdForm.comp (contDiff_snd.comp contDiff_snd)))
  obtain ⟨Cg, hCg0, hCg⟩ := cvr_comp3 hg hKX
  set D : ℝ := 1 + 6 + 4 * Kθ + Kc with hD
  have hD1 : 1 ≤ D := by rw [hD]; linarith
  have hcB : 0 < min 1 (1 / (6 * (4 * Kθ + 2))) := lt_min one_pos (by positivity)
  have hlam' : 0 < 4 / lam := by positivity
  refine ⟨min 1 (1 / (6 * (4 * Kθ + 2))), max (max (Cg * D ^ 3) (4 / lam)) 1, max (max Nθ Nn) Nc, hcB,
    le_max_right _ _, fun N hN ρ hρ hmρ c r hr0 hrcB hΦM hdom hG hrm hvr => ?_⟩
  have hr1 : r ≤ 1 := hrcB.trans (min_le_left _ _)
  have hNθ : Nθ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hNnN : Nn ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hNc : Nc ≤ N := (le_max_right _ _).trans hN
  obtain ⟨hℓsm, hℓj, hℓc⟩ := hθ N hNθ ρ hρ hmρ c hr0 hr1 hΦM hdom hG hrm hvr
  set P := (Is N).P with hP
  set u : E6 := toE6 (bulkProj (Is N).D c) with hu
  set U : Set E7 := ball 0 r with hUdef
  have hn2 : ∀ p ∈ U, ‖p‖ ≤ r := fun p hp => (mem_ball_zero_iff.1 hp).le
  have hq1 : ∀ q ∈ U, ‖q‖ ≤ 1 := fun p hp => (hn2 p hp).trans hr1
  obtain ⟨hcsm, hcj⟩ := hc N hNc ρ hρ hmρ u isOpen_ball hq1 hrm hvr
  set Φ : E7 → BulkCover (Is N).D := bulkChartUp (Is N) c ρ with hΦ
  have hΦsm : ∀ p ∈ U, ContMDiffAt 𝓘₇ 𝓘₇ ∞ Φ p := fun p hp =>
    (hΦM p hp).contMDiffAt (isOpen_ball.mem_nhds hp)
  set ℓ : E7 → (E7 [⋀^Fin 1]→L[ℝ] ℝ) := fun p => ρ⁻¹ • chartReading Φ (thetaCover (Is N).D).val p with hℓ
  set cc : E7 → (Fin 4 → ℝ) := fun p => c6 P (abxBase P ρ u p) with hcc
  set Λh : E7 → (E7 →L[ℝ] E7) := fun p => ρ⁻¹ • abxLam P ρ p with hΛh
  have hΛc : ContDiff ℝ ∞ Λh := (abxLam_contDiff P ρ).const_smul ρ⁻¹
  set a : E7 → (E7 →L[ℝ] E7) × ((E7 [⋀^Fin 1]→L[ℝ] ℝ) × (Fin 4 → ℝ)) := fun p => (Λh p, (ℓ p, cc p)) with ha
  have hnear : ∀ x ∈ U, ‖cc x - 1‖ < δ := fun x hx => by
    have := hNn N hNnN (toE6.symm (abxBase P ρ u x)) (hrm x hx)
    simpa [hcc] using this
  have hrepr : ∀ x ∈ U, ρ⁻¹ ^ 3 • chartReading Φ (phiAdd (Is N)) x = g (a x) := by
    intro x hx
    rw [← cn_psi_eq (Is N) Φ hρ x, hG x hx, cvr_Lam_eq (Is N) Φ isOpen_ball hΦsm ρ u hG hx]
  have hcb : ∀ x ∈ U, cc x ∈ closedBall (1 : Fin 4 → ℝ) δ := fun x hx => by
    rw [mem_closedBall_iff_norm]; exact (hnear x hx).le
  refine ⟨fun x hx j hj => ?_, fun x hx v => ?_⟩
  · have haU : ContDiffOn ℝ 3 a U := by
      refine (hΛc.contDiffOn.of_le (by norm_cast)).prodMk (hℓsm.prodMk (hcsm.of_le (by norm_cast)))
    have haK : ∀ y ∈ U, a y ∈ KX := by
      intro y hy
      refine ⟨mem_closedBall_zero_iff.2 (cvr_lamh_jets P hρ hmρ (hq1 y hy)).1, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff]
        have h1 := hℓc y hy
        have h2 : ‖ℓ y‖ ≤ ‖abxJ (E7.coord 0)‖ + ‖ℓ y - abxJ (E7.coord 0)‖ := by
          calc ‖ℓ y‖ = ‖abxJ (E7.coord 0) + (ℓ y - abxJ (E7.coord 0))‖ := by congr 1; abel
            _ ≤ _ := norm_add_le _ _
        rw [abxJ_norm] at h2
        have := abk_coord0_norm
        have hKr : 4 * Kθ * r ≤ 4 * Kθ := by nlinarith
        linarith
      · exact hcb y hy
    have hDa : ∀ i, 1 ≤ i → i ≤ 3 → ‖iteratedFDeriv ℝ i a x‖ ≤ D := by
      intro i h1 h3
      have hi : (i : ℕ∞ω) ≤ 3 := by exact_mod_cast h3
      have hΛi : ContDiffAt ℝ i Λh x := hΛc.contDiffAt.of_le (by exact_mod_cast le_top)
      have hℓi : ContDiffAt ℝ i ℓ x := (hℓsm.contDiffAt (isOpen_ball.mem_nhds hx)).of_le hi
      have hci : ContDiffAt ℝ i cc x := ((hcsm.contDiffAt (isOpen_ball.mem_nhds hx))).of_le (by exact_mod_cast le_top)
      have e1 := cvr_iter_prod hΛi (hℓi.prodMk hci)
      have e2 := cvr_iter_prod hℓi hci
      have b1 := (cvr_lamh_jets P hρ hmρ (hq1 x hx)).2 i h1 h3
      have b2 := hℓj x hx i h1 h3
      have b3 := hcj x hx i h1 h3
      calc ‖iteratedFDeriv ℝ i a x‖ ≤ ‖iteratedFDeriv ℝ i Λh x‖ + ‖iteratedFDeriv ℝ i (fun y => (ℓ y, cc y)) x‖ := e1
        _ ≤ ‖iteratedFDeriv ℝ i Λh x‖ + (‖iteratedFDeriv ℝ i ℓ x‖ + ‖iteratedFDeriv ℝ i cc x‖) := by gcongr
        _ ≤ 6 + (4 * Kθ + Kc) := by gcongr
        _ ≤ D := by rw [hD]; linarith
    have hres := hCg isOpen_ball haU haK hD1 x hx hDa j hj
    have hev : (fun p => ρ⁻¹ ^ 3 • chartReading Φ (phiAdd (Is N)) p) =ᶠ[nhds x] fun y => g (a y) := by
      filter_upwards [isOpen_ball.mem_nhds hx] with p hp using hrepr p hp
    rw [(hev.iteratedFDeriv ℝ j).self_of_nhds]
    refine hres.trans ?_
    exact (le_max_left _ _).trans (le_max_left _ _)
  · have hpsi := cn_psi_eq (Is N) Φ hρ x
    have hcl : cc x = c6 P (toE6 (bulkProj (Is N).D (Φ x))) := by rw [hG x hx]
    have hnearL : ∀ w, ‖Lam (Is N) Φ ρ x w - w‖ ≤ 1 / 2 * ‖w‖ := by
      intro w
      have h := cvr_Lam_near (Is N) Φ isOpen_ball hΦsm hρ hmρ u hG hx hr0.le (by positivity) (hn2 x hx)
        (K := 4 * Kθ) (hℓc x hx) w
      refine h.trans ?_
      have hr6 : 3 * ((4 * Kθ + 2) * r) ≤ 1 / 2 := by
        have : r ≤ 1 / (6 * (4 * Kθ + 2)) := hrcB.trans (min_le_right _ _)
        have h0 : 0 < 6 * (4 * Kθ + 2) := by positivity
        rw [le_div_iff₀ h0] at this
        nlinarith
      have : 3 * ((4 * Kθ + 2) * r * ‖w‖) = (3 * ((4 * Kθ + 2) * r)) * ‖w‖ := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hr6 (norm_nonneg _)
    have hm := hmet (stdForm (cc x)) ⟨cc x, hcb x hx, rfl⟩ (Lam (Is N) Φ ρ x) hnearL v
    have e : ρ⁻¹ ^ 3 • chartReading Φ (phiAdd (Is N)) x = pullAlt (Lam (Is N) Φ ρ x) (stdForm (cc x)) := by
      rw [hcl]; exact (cn_psi_eq (Is N) Φ hρ x).symm
    rw [e]
    refine le_trans ?_ hm
    have hA : 4 / lam ≤ max (max (Cg * D ^ 3) (4 / lam)) 1 := (le_max_right _ _).trans (le_max_left _ _)
    have hApos : 0 < max (max (Cg * D ^ 3) (4 / lam)) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have : (max (max (Cg * D ^ 3) (4 / lam)) 1)⁻¹ ≤ lam / 4 := by
      rw [inv_le_comm₀ hApos (by positivity)]
      calc (lam / 4)⁻¹ = 4 / lam := by field_simp
        _ ≤ _ := hA
    exact mul_le_mul_of_nonneg_right this (by positivity)

end Approx
end EinsteinSmallDiameter
