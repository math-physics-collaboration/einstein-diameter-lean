import EinsteinSmallDiameter.Approx.ShellBoundsLeavesCutAux5
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesCutAux6

/-!
# The scaled reading of `ω_ρ` in the unwrapped end chart

`sblcx_end_reading`: at a centre of the end with `g_s|x₀| ≤ 2ρ`, `s ≤ g_s|x₀|`, the map
`v ↦ s⁻¹ chartReading (endChartU …) (sbcOmh P AH ρ) v` has jets of order `≤ 3` on the unit ball bounded by a
universal constant (`T ∘ (g/ρ)` times `s⁻¹ dg`, Leibniz).
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
namespace SblcAux

open Construction Existence Nil AHEndModel Models
open ShellReduceAux Phi1RR2

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem sbcx_fS_mdiff (P : Params) (AH : AtiyahHitchinData) {x : E3 × AH.Y} (hx : AH.R₁ < AH.r x.2) :
    MDifferentiableAt 𝓘₇ 𝓘(ℝ, ℝ) (sbcFS P AH) x := by
  have h1 : ContMDiffAt 𝓘(ℝ, E4) 𝓘(ℝ, ℝ) ∞ AH.r x.2 :=
    (AHEndFacts.r_smooth_of_end AH).contMDiffAt
      (IsOpen.mem_nhds (isOpen_lt continuous_const AH.r_continuous) hx)
  have h2 : ContMDiffAt 𝓘₇ 𝓘(ℝ, E4) ∞ (Prod.snd : E3 × AH.Y → AH.Y) x :=
    (CoreStep1Aux.contMDiff_sndN (AHEndFacts.coreYOfEnd AH)).contMDiffAt
  exact (contMDiffAt_const.mul (h1.comp x h2)).mdifferentiableAt (by simp)

theorem sblcx_end_reading : ∃ e₀ : ℝ, 0 ≤ e₀ ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (ρ : ℝ), 0 < ρ →
    ∀ (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ), GHPt P AH north x₀ s (2 * ρ) →
    JB 3 (ball (0 : E7) 1)
      (fun v ↦ s⁻¹ ^ 1 • chartReading (endChartU P AH n₀ north x₀ ψ₀ s) (sbcOmh P AH ρ) v) e₀ := by
  obtain ⟨M, hM0, hM⟩ := sblcx_g_jets
  obtain ⟨CT, hCT0, hCT⟩ := T_jets
  set d : ℝ := max (9 / 4) (2 * M) with hd
  refine ⟨2 ^ 3 * ((Nat.factorial 3 : ℝ) * CT * (max d 1) ^ 3) * M, by positivity, ?_⟩
  intro P AH ρ hρ n₀ north x₀ ψ₀ s h
  have hR := AH.two_lt_R₁
  have hgs := P.gs_pos
  have hh' : GHPt P AH north x₀ s (P.gs * ‖x₀‖) := ⟨h.1, h.2.1, h.2.2.1, le_rfl, h.2.2.2.2⟩
  have hsle : s ≤ P.gs * ‖x₀‖ := h.2.2.1
  have hX2 : P.gs * ‖x₀‖ ≤ 2 * ρ := h.2.2.2.1
  have hX1 : 1 < ‖x₀‖ := by have := h.2.1; linarith
  have hs0 : 0 < s := h.1
  obtain ⟨hg4, hgi⟩ := hM P AH north x₀ s (2 * ρ) h
  set g : E7 → ℝ := fun v ↦ P.gs * ‖x₀ + ghκ P s • ghX3 (wProj v)‖ with hg
  set Ψ := endChartU P AH n₀ north x₀ ψ₀ s with hΨ
  obtain ⟨-, hΨsm, -⟩ := endChartU_props P AH n₀ north x₀ ψ₀ hh'
  have hball : IsOpen (ball (0 : E7) 1) := isOpen_ball
  -- `g_s r_Y ∘ Ψ = g` on the ball
  have hnorm : ∀ v ∈ ball (0 : E7) 1, 7 / 8 * ‖x₀‖ ≤ ‖x₀ + ghκ P s • ghX3 (wProj v)‖ ∧
      ‖x₀ + ghκ P s • ghX3 (wProj v)‖ ≤ 9 / 8 * ‖x₀‖ := by
    intro v hv
    have hv1 : ‖v‖ < 1 := by simpa using hv
    have hw : ‖wProj v‖ ≤ 1 := (prc_wProj_norm_le v).trans hv1.le
    have := u1_gh_ball P AH north x₀ ψ₀ s (2 * ρ) h v hv
    rwa [sqNorm_ghF P AH north x₀ ψ₀ s (2 * ρ) h hw] at this
  have hrΨ : ∀ v ∈ ball (0 : E7) 1, AH.R₁ < AH.r (Ψ v).2 ∧ sbcFS P AH (Ψ v) = g v := by
    intro v hv
    have hv1 : ‖v‖ < 1 := by simpa using hv
    have hw : ‖wProj v‖ ≤ 1 := (prc_wProj_norm_le v).trans hv1.le
    have hR1 := u1_end_R1 P AH north x₀ ψ₀ s (2 * ρ) h v hv
    have h2 : (Ψ v).2 = AH.endMap (ghF P north x₀ ψ₀ s (wProj v)) := rfl
    have h3 : AH.r (Ψ v).2 = sqNorm (ghF P north x₀ ψ₀ s (wProj v)) := by
      rw [h2]; exact AH.r_endMap _ hR1
    refine ⟨by rw [h3]; exact hR1, ?_⟩
    show P.gs * AH.r (Ψ v).2 = g v
    rw [h3, sqNorm_ghF P AH north x₀ ψ₀ s (2 * ρ) h hw]
  have hfeq : ∀ v ∈ ball (0 : E7) 1, (fun v' ↦ sbcFS P AH (Ψ v')) =ᶠ[nhds v] g := by
    intro v hv
    filter_upwards [hball.mem_nhds hv] with v' hv' using (hrΨ v' hv').2
  -- the reading
  have hread : ∀ v ∈ ball (0 : E7) 1, s⁻¹ ^ 1 • chartReading Ψ (sbcOmh P AH ρ) v =
      (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E7) (F := ℝ) (0 : Fin 1)).toLinearIsometry.toContinuousLinearMap
        (T (g v / ρ) • (s⁻¹ • fderiv ℝ g v)) := by
    intro v hv
    have hΨd : MDifferentiableAt 𝓘₇ 𝓘₇ Ψ v :=
      (hΨsm.contMDiffAt (hball.mem_nhds hv)).mdifferentiableAt (by simp)
    have hfd := sbcx_fS_mdiff P AH (hrΨ v hv).1
    rw [sbcx_reading P AH ρ Ψ v hΨd hfd, (hfeq v hv).fderiv_eq, ← (hrΨ v hv).2, pow_one]
    ext m
    simp only [ContinuousAlternatingMap.smul_apply]
    show s⁻¹ * (T (sbcFS P AH (Ψ v) / ρ) * fderiv ℝ g v (m 0)) =
      T (sbcFS P AH (Ψ v) / ρ) * (s⁻¹ * fderiv ℝ g v (m 0))
    ring
  have h3 : ((3 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.2 (by exact_mod_cast le_top)
  -- `u = g/ρ`
  have hs2 : s ≤ 2 * ρ := hsle.trans hX2
  have hcd3 : ∀ i : ℕ, i ≤ 3 → ∀ v ∈ ball (0 : E7) 1, ContDiffAt ℝ i g v := fun i hi v hv ↦
    (hg4.contDiffAt (hball.mem_nhds hv)).of_le (by exact_mod_cast (by omega : i ≤ 4))
  have hu : JB 3 (ball (0 : E7) 1) (fun v ↦ g v / ρ) d := by
    have e : (fun v ↦ g v / ρ) = fun v ↦ ρ⁻¹ • g v := by funext v; simp [div_eq_inv_mul]
    refine ⟨?_, fun i hi v hv ↦ ?_⟩
    · rw [e]
      exact (hg4.of_le (by exact_mod_cast (by norm_num : (3 : ℕ) ≤ 4))).const_smul ρ⁻¹
    · rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ g v / ρ)]
        have hb := (hnorm v hv).2
        have : g v ≤ P.gs * (9 / 8 * ‖x₀‖) := mul_le_mul_of_nonneg_left hb hgs.le
        have h94 : g v / ρ ≤ 9 / 4 := by
          rw [div_le_iff₀ hρ]; nlinarith
        exact h94.trans (le_max_left _ _)
      · rw [e, iteratedFDeriv_const_smul_apply' (a := ρ⁻¹) (hcd3 i hi v hv), norm_smul,
          Real.norm_of_nonneg (by positivity)]
        have := hgi v hv i hpos (by omega)
        calc ρ⁻¹ * ‖iteratedFDeriv ℝ i g v‖ ≤ ρ⁻¹ * (s * M) := by gcongr
          _ ≤ ρ⁻¹ * (2 * ρ * M) := by gcongr
          _ = 2 * M := by field_simp
          _ ≤ d := le_max_right _ _
  have hTu : JB 3 (ball (0 : E7) 1) (fun v ↦ T (g v / ρ)) ((Nat.factorial 3 : ℝ) * CT * (max d 1) ^ 3) :=
    JB.comp (n := 3) hball isOpen_univ (T_contDiff.contDiffOn.of_le h3) hu
      (fun _ _ ↦ mem_univ _) hCT0 (fun v _ i hi ↦ hCT i hi _)
  have hfg : JB 3 (ball (0 : E7) 1) (fderiv ℝ g) (s * M) := by
    refine ⟨hg4.fderiv_of_isOpen hball (m := 3) (by norm_num), fun i hi v hv ↦ ?_⟩
    rw [norm_iteratedFDeriv_fderiv]
    exact hgi v hv (i + 1) (by omega) (by omega)
  have hG1 : JB 3 (ball (0 : E7) 1) (fun v ↦ s⁻¹ • fderiv ℝ g v) M := by
    refine (hfg.smul_const hball s⁻¹).mono le_rfl (le_of_eq ?_)
    rw [abs_of_pos (inv_pos.2 hs0)]
    field_simp
  have hcT0 : 0 ≤ (Nat.factorial 3 : ℝ) * CT * (max d 1) ^ 3 := by positivity
  have hprod := sblcx_JB_smul (n := 3) hball (V := E7 →L[ℝ] ℝ) hcT0 hM0 hTu hG1
  set L : (E7 →L[ℝ] ℝ) →L[ℝ] Alt 1 :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E7) (F := ℝ) (0 : Fin 1)).toLinearIsometry.toContinuousLinearMap with hL
  have hLn : ‖L‖ ≤ 1 := LinearIsometry.norm_toContinuousLinearMap_le _
  have hLj := (hprod.clm hball L).mono le_rfl (c' := 2 ^ 3 * ((Nat.factorial 3 : ℝ) * CT * (max d 1) ^ 3) * M) (by
    calc ‖L‖ * (2 ^ 3 * ((Nat.factorial 3 : ℝ) * CT * (max d 1) ^ 3) * M)
        ≤ 1 * (2 ^ 3 * ((Nat.factorial 3 : ℝ) * CT * (max d 1) ^ 3) * M) := by gcongr
      _ = _ := one_mul _)
  exact hLj.congr hball (fun v hv ↦ (hread v hv).symm)

end SblcAux
end Approx
end EinsteinSmallDiameter
