import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingAux3
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingAux4
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingAux6
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingAuxW1c

/-!
# AtlasModelsCoreReadingAuxW1d: `coH_reading_c3''`

Copy of the assembly `coH_reading'` with `μw = κ⁻¹` (see `AtlasModelsCoreReadingAux8.lean`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace CoreReadingW1

open Construction Existence Nil Models Construction.AHEndModel Phi1RR2 AtlasCpt15 AtlasCpt16 AtlasCpt23 Assembly
  CoreReadingA1 CoreReadingA2 CoreReadingA3 CoreReadingA4 CoreReadingA6

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

set_option maxHeartbeats 2000000 in
theorem coH_reading_c3'' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∀ Cy : ℝ, ∃ (N₁ : ℕ) (Cc : ℝ), 1 ≤ Cc ∧ ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ (chartY : Yc.ah.Y → E4 → Yc.ah.Y) (hc : GoodChartY Yc.ah Cy chartY),
      ∀ k (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH),
      (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) ≤ (Sf.datum hI k).LT / 32 →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ coRX Sf k →
      1 ≤ coK hI Sf k F q * R →
        ∀ t₀ : EuclideanSpace ℝ (Fin 3), ‖t₀‖ ≤ R → ∀ y : Yc.ah.Y, Yc.ah.r y ≤ R →
          ContDiffOn ℝ 3 (fun u : E7 ↦ ((Sf.datum hI k).ρ (Sf.coreMapD hI k F q))⁻¹ ^ 3 • chartReading (fun u : E7 ↦ (coPsiH hI Sf Yc hY k F q) (t₀ + tProj u) (chartY y ((coK hI Sf k F q)⁻¹ • wProj u))) (Sf.datum hI k).φ u) {u | ‖tProj u‖ < 1 / 2 ∧ ‖wProj u‖ < coK hI Sf k F q / 2} ∧
          (∀ j ≤ 3, ∀ u ∈ {u : E7 | ‖tProj u‖ < 1 / 2 ∧ ‖wProj u‖ < coK hI Sf k F q / 2},
            ‖iteratedFDeriv ℝ j (fun u : E7 ↦ ((Sf.datum hI k).ρ (Sf.coreMapD hI k F q))⁻¹ ^ 3 • chartReading (fun u : E7 ↦ (coPsiH hI Sf Yc hY k F q) (t₀ + tProj u) (chartY y ((coK hI Sf k F q)⁻¹ • wProj u))) (Sf.datum hI k).φ u) u‖ * coK hI Sf k F q ^ j ≤ Cc) ∧
          (∀ u ∈ {u : E7 | ‖tProj u‖ < 1 / 2 ∧ ‖wProj u‖ < coK hI Sf k F q / 2},
            IsPositive (((Sf.datum hI k).ρ (Sf.coreMapD hI k F q))⁻¹ ^ 3 • chartReading (fun u : E7 ↦ (coPsiH hI Sf Yc hY k F q) (t₀ + tProj u) (chartY y ((coK hI Sf k F q)⁻¹ • wProj u))) (Sf.datum hI k).φ u) ∧
            ∀ w : E7, Cc⁻¹ * ‖w‖ ^ 2 ≤ ‖frame (((Sf.datum hI k).ρ (Sf.coreMapD hI k F q))⁻¹ ^ 3 • chartReading (fun u : E7 ↦ (coPsiH hI Sf Yc hY k F q) (t₀ + tProj u) (chartY y ((coK hI Sf k F q)⁻¹ • wProj u))) (Sf.datum hI k).φ u) w‖ ^ 2) := by
  intro Cy
  obtain ⟨A, hA0, hprops⟩ := coRA_hat_props Cy
  obtain ⟨δ, hδ0, hδ⟩ := ShellBoundsDiamAux.exists_formInner_add_two_sided
  obtain ⟨ε₁, hε₁0, hε₁⟩ := w4_small (|K A| * |C| + |C| / δ) (by positivity)
  obtain ⟨N₁, hN₁⟩ := coRA_eps_small hI (ε₀ := min (1 / 1000) ε₁) (lt_min (by norm_num) hε₁0)
  set a := coRA_a Cy with ha_def
  have ha1 : 1 ≤ a := coRA_a_ge Cy
  have ha0 : 0 < a := coRA_a_pos Cy
  refine ⟨N₁, max (max 1 (8 * (2 * a) ^ 3 * (A + 1))) (8 * a ^ 2 * A), le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro Sf hT chartY hc k F q _hρ R _hRlo hRX hκR t₀ ht₀ y hy
  obtain ⟨hSC, hSK, -, hNN⟩ := hT
  set s := (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) with hs_def
  set ε' := Scales.ε (Is (k + Sf.N₀)).P with hε'
  have hsg : (Is (k + Sf.N₀)).P.gs ≤ s := coRA_s_ge hI Sf k _
  have hg0 := (Is (k + Sf.N₀)).P.gs_pos
  have hs0 : 0 < s := lt_of_lt_of_le hg0 hsg
  set κ := coK hI Sf k F q with hκ
  have hκdef : κ = (Is (k + Sf.N₀)).P.gs / s := rfl
  rw [hκdef] at hκR
  have hκ0 : 0 < (Is (k + Sf.N₀)).P.gs / s := div_pos hg0 hs0
  have hR0 : 0 < R := by
    by_contra h
    push Not at h
    have hκ1 : (Is (k + Sf.N₀)).P.gs / s ≤ 1 := (div_le_one hs0).2 hsg
    nlinarith
  have hR1 : 1 ≤ R := by
    have hκ1 : (Is (k + Sf.N₀)).P.gs / s ≤ 1 := (div_le_one hs0).2 hsg
    nlinarith
  have hεs := hN₁ Sf hNN k
  have hεs' : ε' ≤ 1 / 1000 := hεs.trans (min_le_left _ _)
  have hεs1 : ε' ≤ ε₁ := hεs.trans (min_le_right _ _)
  have hRX' : R ≤ ε'⁻¹ ^ (1 / 8 : ℝ) := hRX
  obtain ⟨hrc, hr1, hgLT, hε0, hε1⟩ := coRA_tail_ineq (Is (k + Sf.N₀)).P (hI.r1_eq (k + Sf.N₀)) hεs' hR1 hRX'
  -- smallness of the error
  have hlog : 0 ≤ Real.log (1 / ε') := Real.log_nonneg (by rw [le_div_iff₀ hε0, one_mul]; exact hε1)
  have herr : |(Sf.S k).err| = |C| * (ε' * Real.log (1 / ε')) := by
    rw [Sf.err_eq k, hSC, mul_assoc, abs_mul, abs_of_nonneg (mul_nonneg hε0.le hlog)]
  have hKA : Sf.K A = K A := by rw [hSK]
  have hsm1 := hε₁ ε' hε0 hεs1
  have hxx : 0 ≤ ε' * Real.log (1 / ε') := mul_nonneg hε0.le hlog
  have hsmallK : |Sf.K A| * |(Sf.S k).err| ≤ 1 := by
    rw [herr, hKA]
    have : |K A| * (|C| * (ε' * Real.log (1 / ε'))) ≤ (|K A| * |C| + |C| / δ) * (ε' * Real.log (1 / ε')) := by
      have : 0 ≤ |C| / δ * (ε' * Real.log (1 / ε')) := by positivity
      nlinarith
    linarith
  have hsmallδ : (Sf.S k).err ≤ δ := by
    have h1 : |C| / δ * (ε' * Real.log (1 / ε')) ≤ 1 := by
      have : |C| / δ * (ε' * Real.log (1 / ε')) ≤ (|K A| * |C| + |C| / δ) * (ε' * Real.log (1 / ε')) := by
        have : 0 ≤ |K A| * |C| * (ε' * Real.log (1 / ε')) := by positivity
        nlinarith
      linarith
    have h2 : |C| * (ε' * Real.log (1 / ε')) ≤ δ := by
      have := mul_le_mul_of_nonneg_left h1 hδ0.le
      calc |C| * (ε' * Real.log (1 / ε')) = δ * (|C| / δ * (ε' * Real.log (1 / ε'))) := by field_simp
        _ ≤ δ * 1 := this
        _ = δ := mul_one _
    exact (le_abs_self _).trans (herr ▸ h2)
  -- the `Y`-chart over `(Is (k + Sf.N₀)).AH`
  obtain ⟨hgood, hcast, hrcast⟩ := coRA_good_cast (hY (k + Sf.N₀)) hc
  set gY : E4 → (Is (k + Sf.N₀)).AH.Y := fun w ↦ ycast (hY (k + Sf.N₀)).symm (chartY y w) with hgY_def
  have hgY : gY = (fun y w ↦ ycast (hY (k + Sf.N₀)).symm (chartY (ycast (hY (k + Sf.N₀)) y) w)) (ycast (hY (k + Sf.N₀)).symm y) := hcast y
  beta_reduce at hgY
  have hy' : (Is (k + Sf.N₀)).AH.r (ycast (hY (k + Sf.N₀)).symm y) ≤ R := by rw [hrcast]; exact hy
  set Ψ := coRA_chart (Is (k + Sf.N₀)) q q.1.1 s t₀ (fun w ↦ gY (κ⁻¹ • w)) with hΨ_def
  set ωF := TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap (Is (k + Sf.N₀)) F) (Sf.S k).φ with hωF
  have hf0 : ContMDiff 𝓘₇ 𝓘₇ ∞ (coreMap (Is (k + Sf.N₀)) F) := coreMap_smooth _ F
  have hld : IsLocalDiffeomorph 𝓘₇ 𝓘₇ ∞ (coreMap (Is (k + Sf.N₀)) F) := coreMap_localDiffeo _ F
  have hωsm : TauCeti.IsSmoothForm 𝓘₇ ∞ ωF := (Sf.S k).smooth.mpullback hf0
  have hωpos : ∀ q', IsPositive (atPoint (k := 3) ωF q') := by
    intro q'
    obtain ⟨B0, hB⟩ := hld.isInvertible_mfderiv (by simp) q'
    let B : E7 ≃L[ℝ] E7 := B0
    have e : atPoint (k := 3) ωF q' = pullAlt (B : E7 →L[ℝ] E7) (atPoint (k := 3) (Sf.S k).φ (coreMap (Is (k + Sf.N₀)) F q')) := by
      ext v
      show (Sf.S k).φ (coreMap (Is (k + Sf.N₀)) F q') (fun i => mfderiv 𝓘₇ 𝓘₇ (coreMap (Is (k + Sf.N₀)) F) q' (v i)) = _
      rw [← hB]; rfl
    rw [e]
    exact csAux_isPositive_pullAlt ((Sf.S k).positive _) B
  have hrc0 : 0 < Scales.rc (Is (k + Sf.N₀)).P := by
    unfold Scales.rc; linarith [(Is (k + Sf.N₀)).P.LT_pos]
  -- data of the re-centred chart at `τ`
  set eS : EuclideanSpace ℝ (Fin 3) → ℝ := fun τ ↦ s * (t₀ + τ) 1 * (Is (k + Sf.N₀)).P.LT / ((Is (k + Sf.N₀)).P.L2 * (Is (k + Sf.N₀)).P.L3) with heS
  set μ : ℝ := a * s / (Is (k + Sf.N₀)).P.gs with hμ
  set Lτ : EuclideanSpace ℝ (Fin 3) → E7 →L[ℝ] E7 := fun τ ↦ coRA_lin μ κ⁻¹ (eS τ) with hLτ
  set cτ : EuclideanSpace ℝ (Fin 3) → E7 := fun τ ↦ -(Lτ τ (coRA_emb τ)) with hcτ
  set Φh : EuclideanSpace ℝ (Fin 3) → E7 → CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH :=
    fun τ ↦ coRA_hat (Is (k + Sf.N₀)) q (nMul q.1.1 (nScale (Is (k + Sf.N₀)).P s (t₀ + τ))) gY a with hΦh
  set s' : ℝ := (Is (k + Sf.N₀)).P.gs / a with hs'
  have hsa0 : 0 < s' := div_pos hg0 ha0
  have hsag : s' ≤ (Is (k + Sf.N₀)).P.gs := div_le_self hg0.le ha1
  set Gτ : EuclideanSpace ℝ (Fin 3) → E7 → Alt 3 := fun τ q' ↦ s'⁻¹ ^ 3 • chartReading (Φh τ) ωF q' with hGτ
  have hΦprops : ∀ τ, ContMDiff 𝓘₇ 𝓘₇ ∞ (Φh τ) ∧ ContDiff ℝ ∞ (Gτ τ) ∧
      (∀ q' ∈ ball (0 : E7) 1, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (Gτ τ) q'‖ ≤ A + 1) ∧
      ∀ q' ∈ ball (0 : E7) 1, IsPositive (Gτ τ q') ∧ ∀ v : E7, (2 * A)⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (Gτ τ q') v‖ ^ 2 := by
    intro τ
    obtain ⟨hsm, hreg, hRef⟩ := hprops (Is (k + Sf.N₀)) _ hgood q (nMul q.1.1 (nScale (Is (k + Sf.N₀)).P s (t₀ + τ)))
      (ycast (hY (k + Sf.N₀)).symm y) R hy' hrc hr1 hgLT
    rw [← hgY] at hsm hreg hRef
    obtain ⟨h1, h2⟩ := coRA_G_close Sf k F (Φh τ) hsa0 hsag hsm hreg hRef
    have hGeq : Gτ τ = (fun q' ↦ s'⁻¹ ^ 3 • chartReading (Φh τ) (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) q') +
        coRA_G Sf k F (Φh τ) s' := by
      funext q'
      simp only [hGτ, coRA_G, Pi.add_apply, smul_sub]
      abel
    have hPcd : ContDiff ℝ ∞ (fun q' ↦ s'⁻¹ ^ 3 • chartReading (Φh τ) (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) q') :=
      (reading_cd_top (Φh τ) hsm _ (phiProd_smooth _ _)).const_smul _
    refine ⟨hsm, ?_, ?_, ?_⟩
    · rw [hGeq]; exact hPcd.add h1
    · intro q' hq' j hj
      rw [hGeq]
      have hj' : ((j : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by exact_mod_cast le_top
      have e := iteratedFDeriv_add_apply (i := j) (x := q') (hPcd.contDiffAt.of_le hj') (h1.contDiffAt.of_le hj')
      have hP := jets_of_holder hA0.le hRef.2.1 j hj q' hq'
      have hGj := h2 q' hq' j hj
      calc _ = ‖iteratedFDeriv ℝ j (fun q' ↦ s'⁻¹ ^ 3 • chartReading (Φh τ) (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) q') q' +
            iteratedFDeriv ℝ j (coRA_G Sf k F (Φh τ) s') q'‖ := by rw [← e]
        _ ≤ _ := norm_add_le _ _
        _ ≤ A + 1 := by linarith
    · intro q' hq'
      have hs'i : s'⁻¹ ≠ 0 := inv_ne_zero hsa0.ne'
      have hRq := hRef.2.2 q' hq'
      have hinj : Function.Injective (mfderiv 𝓘₇ 𝓘₇ (Φh τ) q') := by
        have h2' : IsPositive (pullAlt (mfderiv 𝓘₇ 𝓘₇ (Φh τ) q')
            (atPoint (k := 3) (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) (Φh τ q'))) :=
          pos_of_smul_pos hs'i hRq.1
        exact ShellReduceAux5.pullAlt_pos_inj h2'
      have hinv := isInv_of_inj _ hinj
      have hposR : IsPositive (Gτ τ q') :=
        csAux_isPositive_smul (apa_reading_pos (Φh τ) ωF q' hinv (hωpos (Φh τ q'))) hs'i
      refine ⟨hposR, fun v => ?_⟩
      have hq1 : (Is (k + Sf.N₀)).P.gs * (Is (k + Sf.N₀)).AH.r (Φh τ q').1.2 ≤ 2 * Scales.rc (Is (k + Sf.N₀)).P :=
        (hreg q').le.trans (by linarith)
      have hw1 := apa_phiProd_pos (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH (Φh τ q')
      have hcl0 := (Sf.S k).close F (Φh τ q') hq1
      obtain ⟨hpos2, hhalf⟩ := hδ _ _ hw1 (hcl0.trans hsmallδ)
      have hh : ∀ v : E7, (1 / 2) * formInner (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH (Φh τ q')) v v ≤
          formInner (ωF (Φh τ q')) v v := by
        intro v
        exact le_of_le_of_eq (hhalf v).1 (congrArg (fun x => formInner x v v) (add_sub_cancel _ _))
      have key := read_metric_half (w₁ := phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH (Φh τ q')) (w₂ := ωF (Φh τ q'))
        hw1 (hωpos (Φh τ q')) (mfderiv 𝓘₇ 𝓘₇ (Φh τ) q') hinj (inv_pos.2 hsa0) hh v
      have h0 : A⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (s'⁻¹ ^ 3 • (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH (Φh τ q')).compContinuousLinearMap
          (mfderiv 𝓘₇ 𝓘₇ (Φh τ) q')) v‖ ^ 2 := hRq.2 v
      show (2 * A)⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (s'⁻¹ ^ 3 • (ωF (Φh τ q')).compContinuousLinearMap (mfderiv 𝓘₇ 𝓘₇ (Φh τ) q')) v‖ ^ 2
      have : (2 * A)⁻¹ = (1 / 2) * A⁻¹ := by field_simp
      rw [this, mul_assoc]
      calc (1 / 2) * (A⁻¹ * ‖v‖ ^ 2) ≤ (1 / 2) * ‖frame (s'⁻¹ ^ 3 • (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH (Φh τ q')).compContinuousLinearMap (mfderiv 𝓘₇ 𝓘₇ (Φh τ) q')) v‖ ^ 2 := by gcongr
        _ ≤ _ := key
  have hΨeq : ∀ τ, Ψ = fun p ↦ Φh τ (Lτ τ p + cτ τ) := fun τ => by
    rw [hΨ_def, coRA_chart_eq' (Is (k + Sf.N₀)) q q.1.1 s a ha0.ne' t₀ τ gY κ⁻¹]
  have haff : ∀ τ (p : E7), HasFDerivAt (fun p ↦ Lτ τ p + cτ τ) (Lτ τ) p := fun τ p ↦
    (Lτ τ).hasFDerivAt.add_const _
  have hΨsm : ContMDiff 𝓘₇ 𝓘₇ ∞ Ψ := by
    rw [hΨeq 0]
    exact (hΦprops 0).1.comp (((Lτ 0).contDiff.add contDiff_const).contMDiff)
  set c : ℝ := (Is (k + Sf.N₀)).P.gs / s / a with hcdef
  set f : E7 → Alt 3 := fun u ↦ s⁻¹ ^ 3 • chartReading (fun u : E7 ↦ (coPsiH hI Sf Yc hY k F q) (t₀ + tProj u)
    (chartY y (κ⁻¹ • wProj u))) (Sf.datum hI k).φ u with hf
  have hrepr : ∀ τ, f = fun p ↦ pullAlt (c • Lτ τ) (Gτ τ (Lτ τ p + cτ τ)) := by
    intro τ
    funext p
    have hcomp : chartReading (fun u : E7 ↦ (coPsiH hI Sf Yc hY k F q) (t₀ + tProj u)
        (chartY y (κ⁻¹ • wProj u))) (Sf.datum hI k).φ p = chartReading Ψ ωF p :=
      apa_reading_comp (Sf.datum hI k).toSevenManifold (Sf.coreMapD hI k F) hf0 Ψ hΨsm (Sf.datum hI k).φ p
    have hmd : MDifferentiableAt 𝓘₇ 𝓘₇ (Φh τ) (Lτ τ p + cτ τ) :=
      ((hΦprops τ).1.mdifferentiable (by simp)) _
    have hr : chartReading Ψ ωF p = pullAlt (Lτ τ) (chartReading (Φh τ) ωF (Lτ τ p + cτ τ)) := by
      rw [hΨeq τ, reading_comp_at (Φh τ) ωF (fun p ↦ Lτ τ p + cτ τ) p (haff τ p).differentiableAt hmd,
        (haff τ p).fderiv]
    have e1 : s' / s = c := by rw [hs', hcdef]; ring
    show s⁻¹ ^ 3 • chartReading (fun u : E7 ↦ (coPsiH hI Sf Yc hY k F q) (t₀ + tProj u)
        (chartY y (κ⁻¹ • wProj u))) (Sf.datum hI k).φ p = _
    rw [hcomp, hr, w4_rescale (Lτ τ) _ hs0.ne' hsa0.ne', e1]
  have hfcd : ContDiff ℝ 3 f := by
    rw [hrepr 0]
    have hG : ContDiff ℝ 3 (Gτ 0) := ((hΦprops 0).2.1).of_le (by simp)
    exact (pullCLM (c • Lτ 0) : Alt 3 →L[ℝ] Alt 3).contDiff.comp (hG.comp ((Lτ 0).contDiff.add contDiff_const))
  -- constants of `B = c L`
  have hκinv : κ⁻¹ = s / (Is (k + Sf.N₀)).P.gs := by rw [hκdef, inv_div]
  have hc1 : c * μ = 1 := by rw [hcdef, hμ]; field_simp
  have hc2 : c * κ⁻¹ = a⁻¹ := by rw [hcdef, hκinv]; field_simp
  have hκ0' : 0 < κ := hκdef ▸ hκ0
  have hcyl : ∀ u ∈ {u : E7 | ‖tProj u‖ < 1 / 2 ∧ ‖wProj u‖ < κ / 2},
      |eS (tProj u)| ≤ 1 ∧ Lτ (tProj u) u + cτ (tProj u) ∈ ball (0 : E7) (1 / 2) := by
    intro u hu
    obtain ⟨hut, huw⟩ := hu
    refine ⟨?_, ?_⟩
    · have ht1 : |(t₀ + tProj u) 1| ≤ R + 1 := by
        have h1 : ‖(t₀ + tProj u) 1‖ ≤ ‖t₀ + tProj u‖ := PiLp.norm_apply_le (t₀ + tProj u) 1
        rw [Real.norm_eq_abs] at h1
        have h2 := norm_add_le t₀ (tProj u)
        linarith
      exact coRA_shear_le (Is (k + Sf.N₀)).P hsg hκR ht1 hεs' hR1 hRX'
    · have e2 : Lτ (tProj u) u + cτ (tProj u) = coRA_lin μ κ⁻¹ (eS (tProj u)) (u - coRA_emb (tProj u)) := by
        rw [map_sub, sub_eq_add_neg]
      rw [e2, mem_ball_zero_iff]
      have := w4_anchor μ κ⁻¹ (eS (tProj u)) u
      rw [abs_of_pos (inv_pos.2 hκ0')] at this
      have h3 : κ⁻¹ * ‖wProj u‖ < 1 / 2 := by
        calc κ⁻¹ * ‖wProj u‖ < κ⁻¹ * (κ / 2) := by gcongr
          _ = 1 / 2 := by field_simp
      linarith
  have hBn : ∀ τ, |eS τ| ≤ 1 → ‖c • Lτ τ‖ ≤ 2 := fun τ he => w4_B_norm ha1 he hc1 hc2
  have hLn : ∀ τ, |eS τ| ≤ 1 → ‖Lτ τ‖ ≤ 2 * a * κ⁻¹ := by
    intro τ he
    have hn := coRA_lin_norm μ κ⁻¹ (eS τ)
    have hκi : 0 < κ⁻¹ := inv_pos.2 hκ0'
    have hμe : μ = a * κ⁻¹ := by rw [hμ, hκinv]; ring
    refine hn.trans (max_le ?_ ?_)
    · rw [abs_of_pos hκi]; nlinarith
    · rw [hμe, abs_of_pos (mul_pos ha0 hκi)]
      have hp : 0 ≤ a * κ⁻¹ := (mul_pos ha0 hκi).le
      nlinarith [mul_le_mul_of_nonneg_left he hp]
  refine ⟨hfcd.contDiffOn, ?_, ?_⟩
  · intro j hj u hu
    obtain ⟨he, hmem⟩ := hcyl u hu
    set τ := tProj u with hτ
    have hmem1 : Lτ τ u + cτ τ ∈ ball (0 : E7) 1 := ball_subset_ball (by norm_num) hmem
    have hG3 : ContDiff ℝ 3 (Gτ τ) := ((hΦprops τ).2.1).of_le (by simp)
    have hit := coRA_iter_transfer hG3 (c • Lτ τ) (Lτ τ) (cτ τ) u hj
    rw [← hrepr τ] at hit
    have hGj := (hΦprops τ).2.2.1 _ hmem1 j hj
    have hBn' := hBn τ he
    have hLn' := hLn τ he
    have hκj : 0 ≤ κ ^ j := by positivity
    have hstep : ‖iteratedFDeriv ℝ j f u‖ ≤ 2 ^ 3 * ((2 * a * κ⁻¹) ^ j * (A + 1)) := by
      refine hit.trans ?_
      have h1 : ‖c • Lτ τ‖ ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hBn' 3
      have h2 : ‖Lτ τ‖ ^ j ≤ (2 * a * κ⁻¹) ^ j := pow_le_pow_left₀ (norm_nonneg _) hLn' j
      have h3 : 0 ≤ ‖Lτ τ‖ ^ j * ‖iteratedFDeriv ℝ j (Gτ τ) (Lτ τ u + cτ τ)‖ := by positivity
      exact mul_le_mul h1 (mul_le_mul h2 hGj (norm_nonneg _) (by positivity)) h3 (by positivity)
    have e3 : (2 * a * κ⁻¹) ^ j * κ ^ j = (2 * a) ^ j := by
      rw [← mul_pow, mul_assoc, inv_mul_cancel₀ hκ0'.ne', mul_one]
    have h2a : (2 * a) ^ j ≤ (2 * a) ^ 3 := pow_le_pow_right₀ (by linarith) hj
    calc ‖iteratedFDeriv ℝ j f u‖ * κ ^ j ≤ 2 ^ 3 * ((2 * a * κ⁻¹) ^ j * (A + 1)) * κ ^ j :=
          mul_le_mul_of_nonneg_right hstep hκj
      _ = 8 * ((2 * a * κ⁻¹) ^ j * κ ^ j) * (A + 1) := by ring
      _ = 8 * (2 * a) ^ j * (A + 1) := by rw [e3]
      _ ≤ 8 * (2 * a) ^ 3 * (A + 1) := by gcongr
      _ ≤ _ := by exact (le_max_right 1 _).trans (le_max_left _ _)
  · intro u hu
    obtain ⟨he, hmem⟩ := hcyl u hu
    set τ := tProj u with hτ
    have hmem1 : Lτ τ u + cτ τ ∈ ball (0 : E7) 1 := ball_subset_ball (by norm_num) hmem
    obtain ⟨hGpos, hGmet⟩ := (hΦprops τ).2.2.2 _ hmem1
    have hBl := fun v => w4_B_lower (c := c) (μt := μ) (μw := κ⁻¹) (e := eS τ) ha1 he hc1 hc2 v
    have hBinj : Function.Injective (c • Lτ τ) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have := hBl v
      rw [hLτ] at hv
      simp only [hv, norm_zero] at this
      have h0 : ‖v‖ ^ 2 ≤ 0 := by simpa using this
      exact norm_eq_zero.1 (by nlinarith [norm_nonneg v])
    have hfu : f u = pullAlt (c • Lτ τ) (Gτ τ (Lτ τ u + cτ τ)) := congrFun (hrepr τ) u
    show IsPositive (f u) ∧ ∀ w : E7, _ ≤ ‖frame (f u) w‖ ^ 2
    rw [hfu]
    refine ⟨w4_pos_pull hGpos _ hBinj, fun w => ?_⟩
    rw [w4_frame_pull hGpos _ hBinj w]
    have h1 := hGmet ((c • Lτ τ) w)
    have h2 := hBl w
    have hCc : 8 * a ^ 2 * A ≤ max (max 1 (8 * (2 * a) ^ 3 * (A + 1))) (8 * a ^ 2 * A) := le_max_right _ _
    have hpos : 0 < 8 * a ^ 2 * A := by positivity
    have hinv : (max (max 1 (8 * (2 * a) ^ 3 * (A + 1))) (8 * a ^ 2 * A))⁻¹ ≤ (8 * a ^ 2 * A)⁻¹ :=
      inv_anti₀ hpos hCc
    have h3 : (8 * a ^ 2 * A)⁻¹ * ‖w‖ ^ 2 ≤ (2 * A)⁻¹ * ‖(c • Lτ τ) w‖ ^ 2 := by
      have e : (8 * a ^ 2 * A)⁻¹ = (2 * A)⁻¹ * (4 * a ^ 2)⁻¹ := by field_simp; ring
      rw [e, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [inv_mul_le_iff₀ (by positivity)]
      linarith
    calc (max (max 1 (8 * (2 * a) ^ 3 * (A + 1))) (8 * a ^ 2 * A))⁻¹ * ‖w‖ ^ 2 ≤ (8 * a ^ 2 * A)⁻¹ * ‖w‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hinv (by positivity)
      _ ≤ _ := h3.trans h1

end CoreReadingW1
end Approx
end EinsteinSmallDiameter
