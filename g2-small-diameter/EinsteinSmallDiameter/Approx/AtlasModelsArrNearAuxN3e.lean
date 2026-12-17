import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN3d
import EinsteinSmallDiameter.Approx.AtlasModelsArrWeightAux2
import EinsteinSmallDiameter.Approx.PointRef

/-!
# Near-plane coframe, file e: the structure of the source coframe `s⁻¹ cofrMap traPhi` (pointwise)

For the unsquashed array chart `traPhi = bulkChartUp(c_v, s, afVec F ·)` and `y` in a ball on which the flows exist:
the `θ`-row is `coord 0 + 𝔞(y)` with `𝔞(y) = traErr(y)` killing `e₀`, the `e`-rows are `coord(j+1) ∘ traAfL F` plus an error
`≤ 4 m̃ s ‖y‖`, all exactly (`n3_src_point`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNear
namespace N3

open Construction Existence Nil Models BulkTorsion ShellReduceAux

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- `afVec F` is onto (an isometric linear endomorphism of a finite-dimensional space). -/
theorem n3_afVec_surj (F : Fam) (p : E7) : ∃ u : E7, afVec F u = p := by
  have hinj : Function.Injective (traAfL F) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have := tra_afVec_norm F u
    rw [← tra_afL_apply, hu, norm_zero] at this
    exact norm_eq_zero.1 this.symm
  have hsurj : Function.Surjective (traAfL F).toLinearMap :=
    LinearMap.surjective_of_injective (f := (traAfL F).toLinearMap) hinj
  obtain ⟨u, hu⟩ := hsurj p
  exact ⟨u, hu⟩

theorem n3_src_erow (I : ConstructionInput) (p₀ : BulkCover I.D) (fr : ArrFrame) {s : ℝ} (hs : 0 < s) (v : E7)
    {R' : ℝ}
    (hdom : ∀ u : E7, ‖u‖ < R' → ((1 : ℝ), arrCentre I p₀ fr s v) ∈
      TauCeti.flowDomain (hVec I (s • v16 (afVec fr.F u)))) (y : E7) (hy : ‖y‖ < R') :
    (∀ j : Fin 6, s⁻¹ • chartReading (traPhi I p₀ fr s v) (coframeCover I.D j) y =
      pullAlt (traAfL fr.F) (abxJ (E7.coord j.succ) + (abxJ.comp (abxTE I.P s⁻¹ s j)) (afVec fr.F y))) ∧
    (∀ j : Fin 6, ‖abxJ.comp (abxTE I.P s⁻¹ s j)‖ ≤ 4 * (Scales.mt I.P * s)) ∧
    (∀ y' : E7, ‖y'‖ < R' → ContMDiffAt 𝓘₇ 𝓘₇ ∞ (traPhi I p₀ fr s v) y') := by
  set c := arrCentre I p₀ fr s v with hc
  set Φ := traPhi I p₀ fr s v with hΦ
  set Φ0 := bulkChartUp I c s with hΦ0
  have hΦsm : ∀ y' : E7, ‖y'‖ < R' → ContMDiffAt 𝓘₇ 𝓘₇ ∞ Φ y' := fun y' hy' =>
    abx_chart_smoothAt I c s (w := afVec fr.F) (traAfL fr.F).contDiff (hdom y' hy')
  have hΦ0sm : ∀ p : E7, ‖p‖ < R' → ContMDiffAt 𝓘₇ 𝓘₇ ∞ Φ0 p := fun p hp => by
    obtain ⟨u, hu⟩ := n3_afVec_surj fr.F p
    have hun : ‖u‖ < R' := by rw [← tra_afVec_norm fr.F u, hu]; exact hp
    have hd := hdom u hun
    rw [hu] at hd
    exact abx_chart_smoothAt I c s (w := fun x => x) contDiff_id hd
  have hbase : ∀ p : E7, ‖p‖ < R' → toE6 (bulkProj I.D (Φ0 p)) = abxBase I.P s (toE6 (bulkProj I.D c)) p := fun p hp => by
    obtain ⟨u, hu⟩ := n3_afVec_surj fr.F p
    have hun : ‖u‖ < R' := by rw [← tra_afVec_norm fr.F u, hu]; exact hp
    have hd := hdom u hun
    rw [hu] at hd
    exact abx_chartUp_base I c s p hd
  have hyA : ‖afVec fr.F y‖ < R' := by rw [tra_afVec_norm]; exact hy
  -- the e-rows of `Φ0`
  have herow := fun j : Fin 6 => hiB_e_affine I Φ0 (r := R')
    (fun p hp => hΦ0sm p (by simpa using hp)) hs (toE6 (bulkProj I.D c))
    (fun p hp => hbase p (by simpa using hp)) j
  -- the e-rows of `Φ`
  have hev : Φ =ᶠ[nhds y] Φ0 ∘ (traAfL fr.F) := Filter.Eventually.of_forall (fun x => rfl)
  have hΦ0d : MDifferentiableAt 𝓘₇ 𝓘₇ Φ0 (traAfL fr.F y) :=
    ((hΦ0sm (afVec fr.F y) hyA).mdifferentiableAt (by simp))
  refine ⟨fun j => ?_, fun j => (herow j).2, hΦsm⟩
  have hchain := chartReading_chain (coframeCover I.D j) y hev hΦ0d (traAfL fr.F).differentiableAt
  rw [hchain, ContinuousLinearMap.fderiv, ← pullAlt_smul_right]
  congr 1
  exact (herow j).1 (afVec fr.F y) (by simpa using hyA)

theorem n3_src_point (I : ConstructionInput) (p₀ : BulkCover I.D) (fr : ArrFrame) {s : ℝ} (hs : 0 < s) (v : E7)
    {R' : ℝ}
    (hdom : ∀ u : E7, ‖u‖ < R' → ((1 : ℝ), arrCentre I p₀ fr s v) ∈
      TauCeti.flowDomain (hVec I (s • v16 (afVec fr.F u)))) (y : E7) (hy : ‖y‖ < R') :
    (∀ w, E7.coord 0 ((s⁻¹ • cofrMap I (traPhi I p₀ fr s v) y) w) =
      E7.coord 0 w + n3_altL (traErr I (traPhi I p₀ fr s v) s y) w) ∧
    (∀ (w : E7) (j : Fin 6), E7.coord j.succ ((s⁻¹ • cofrMap I (traPhi I p₀ fr s v) y) w) =
      E7.coord j.succ (traAfL fr.F w) +
        (abxJ.comp (abxTE I.P s⁻¹ s j)) (afVec fr.F y) ![traAfL fr.F w]) ∧
    n3_altL (traErr I (traPhi I p₀ fr s v) s y) (E7.e 0) = 0 ∧
    ∀ j : Fin 6, ‖(abxJ.comp (abxTE I.P s⁻¹ s j)) (afVec fr.F y)‖ ≤ 4 * (Scales.mt I.P * s) * ‖y‖ := by
  set c := arrCentre I p₀ fr s v with hc
  set Φ := traPhi I p₀ fr s v with hΦ
  set Φ0 := bulkChartUp I c s with hΦ0
  have hΦsm : ∀ y' : E7, ‖y'‖ < R' → ContMDiffAt 𝓘₇ 𝓘₇ ∞ Φ y' := fun y' hy' =>
    abx_chart_smoothAt I c s (w := afVec fr.F) (traAfL fr.F).contDiff (hdom y' hy')
  have hΦ0sm : ∀ p : E7, ‖p‖ < R' → ContMDiffAt 𝓘₇ 𝓘₇ ∞ Φ0 p := fun p hp => by
    obtain ⟨u, hu⟩ := n3_afVec_surj fr.F p
    have hun : ‖u‖ < R' := by rw [← tra_afVec_norm fr.F u, hu]; exact hp
    have hd := hdom u hun
    rw [hu] at hd
    exact abx_chart_smoothAt I c s (w := fun x => x) contDiff_id hd
  have hbase : ∀ p : E7, ‖p‖ < R' → toE6 (bulkProj I.D (Φ0 p)) = abxBase I.P s (toE6 (bulkProj I.D c)) p := fun p hp => by
    obtain ⟨u, hu⟩ := n3_afVec_surj fr.F p
    have hun : ‖u‖ < R' := by rw [← tra_afVec_norm fr.F u, hu]; exact hp
    have hd := hdom u hun
    rw [hu] at hd
    exact abx_chartUp_base I c s p hd
  have hyA : ‖afVec fr.F y‖ < R' := by rw [tra_afVec_norm]; exact hy
  -- the e-rows of `Φ0`
  have herow := fun j : Fin 6 => hiB_e_affine I Φ0 (r := R')
    (fun p hp => hΦ0sm p (by simpa using hp)) hs (toE6 (bulkProj I.D c))
    (fun p hp => hbase p (by simpa using hp)) j
  -- the e-rows of `Φ`
  have hev : Φ =ᶠ[nhds y] Φ0 ∘ (traAfL fr.F) := Filter.Eventually.of_forall (fun x => rfl)
  have hΦ0d : MDifferentiableAt 𝓘₇ 𝓘₇ Φ0 (traAfL fr.F y) :=
    ((hΦ0sm (afVec fr.F y) hyA).mdifferentiableAt (by simp))
  have herowΦ : ∀ j : Fin 6, s⁻¹ • chartReading Φ (coframeCover I.D j) y =
      pullAlt (traAfL fr.F) (abxJ (E7.coord j.succ) + (abxJ.comp (abxTE I.P s⁻¹ s j)) (afVec fr.F y)) := by
    intro j
    have hchain := chartReading_chain (coframeCover I.D j) y hev hΦ0d (traAfL fr.F).differentiableAt
    rw [hchain, ContinuousLinearMap.fderiv, ← pullAlt_smul_right]
    congr 1
    exact (herow j).1 (afVec fr.F y) (by simpa using hyA)
  have hrows := n3_cofrMap_rows I Φ y
  have hcoordrow : ∀ (k : Fin 7) (w : E7), E7.coord k ((s⁻¹ • cofrMap I Φ y) w) =
      (s⁻¹ • chartReading Φ (n3_row I k) y) ![w] := by
    intro k w
    rw [ContinuousLinearMap.smul_apply, map_smul, hrows, n3_mat_coord]
    simp
  have hθrow : ∀ w : E7, (s⁻¹ • chartReading Φ (thetaCover I.D).val y) ![w] =
      E7.coord 0 w + traErr I Φ s y ![w] := by
    intro w
    have : s⁻¹ • chartReading Φ (thetaCover I.D).val y = abxJ (E7.coord 0) + traErr I Φ s y := by
      unfold traErr; abel
    rw [this]
    simp [abxJ_apply]
  have hL : ∀ w : E7, (fun i : Fin 1 => (traAfL fr.F) (![w] i)) = ![traAfL fr.F w] := fun w => by
    funext i; fin_cases i; rfl
  refine ⟨fun w => ?_, fun w j => ?_, ?_, fun j => ?_⟩
  · rw [hcoordrow]
    have h0 : n3_row I 0 = (thetaCover I.D).val := by simp [n3_row]
    rw [h0, hθrow, n3_altL_apply]
  · rw [hcoordrow]
    have h0 : n3_row I j.succ = coframeCover I.D j := by simp [n3_row]
    rw [h0, herowΦ j, pullAlt_apply, hL w]
    simp [abxJ_apply]
  · rw [n3_altL_apply]
    have hrot : ∀ (y' : E7) (t : ℝ), Φ (y' + t • E7.e 0) = rotB I (s * t / I.P.gs) (Φ y') :=
      fun y' t => tra_phi_rot I p₀ fr s v y' t
    have h1 := n3_theta_e0 I Φ s hrot y ((hΦsm y hy).mdifferentiableAt (by simp))
    have h2 : traErr I Φ s y ![E7.e 0] = s⁻¹ * s - 1 := by
      unfold traErr
      simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul, h1, abxJ_apply,
        E7.coord_e]
      simp
    rw [h2]; field_simp; ring
  · calc ‖(abxJ.comp (abxTE I.P s⁻¹ s j)) (afVec fr.F y)‖
        ≤ ‖abxJ.comp (abxTE I.P s⁻¹ s j)‖ * ‖afVec fr.F y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 4 * (Scales.mt I.P * s) * ‖y‖ := by
          rw [tra_afVec_norm]
          exact mul_le_mul_of_nonneg_right (herow j).2 (norm_nonneg _)

end N3
end ArrNear
end Approx
end EinsteinSmallDiameter
