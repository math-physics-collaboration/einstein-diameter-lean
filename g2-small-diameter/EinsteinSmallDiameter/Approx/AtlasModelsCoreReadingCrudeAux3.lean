import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingCrudeAux2
import EinsteinSmallDiameter.Approx.AtlasRawGeneric
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingAux7

/-!
# AtlasModelsCoreReadingCrudeAux3: CR3, `coC_corr_small'`

`coC_corr_small'` is the statement of the lemma `coC_corr_small` (`AtlasModelsCoreReadingCrude.lean`) with the extra
hypothesis `hc4` (order-`1..3` `GoodChartY` conjunct; it is `hc.2.2.2.2.2.2.2`).
Proof (no covering of the ball, re-centring at every point as in the honest lemma): at `p ∈ B(0,1/2)`, `crC_factor` gives
`Phat = Φh ∘ π′ ∘ (L · + c)` near `p`, `Φh = crEnd(…)` the end chart at scale `s_e`; `crC_endRef` + `close3` (`crA_G_close`)
bound the jets of `G = s_e⁻³Φh^*(φ_app − φ_prod)` on `B(0,1)` by `E = |K(A₀)||err|`; near `p`,
`s⁻³(Φ^*φ_app − Phat^*φ_prod) = pullAlt((s_e/s)L)(G′(L · + c))` with `G′ = pullAlt(Dπ′)(G ∘ π′)` (chain rule), and
`crA_pull_jets` bounds the jets of `G′` at the anchor `L p + c` (`π′ = 0` there) by `36(1+Cf)⁵E`; `crA_transfer_holder'` with
`‖pullCLM((s_e/s)L)‖ ≤ Cf(R+1)` (RANK-ONE bound, not `‖·‖³`) and `‖L‖ ≤ Cf(R+1)²` gives `≤ 4Cf³(R+1)⁵·36(1+Cf)⁵E`, and
`crA_final_arith` (`(R+1)⁵ε log(1/ε) ≤ 256ε^{1/4}`, `R ≤ coRX = ε^{-1/8}`) closes.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
namespace CrudeA3

open Construction Existence Nil Models Construction.AHEndModel Phi1RR2 AtlasCpt15 AtlasCpt23
  CoreReadingA1 CoreReadingA2 CoreReadingA4 CoreReadingA6 CoreReadingA7 CrudeA1 CrudeA2

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

/-- `close3` in a chart with `RefPhi` and the region conditions at every point (variant of `coRA_G_close` for scales
`s' ≤ g_s r_Y` instead of `s' ≤ g_s`). -/
theorem crA_G_close (Sf : SolFamily Is) (k : ℕ) (F : Fam)
    (Φ : E7 → CoreCover (IK Sf k).P (IK Sf k).AH) {s' A : ℝ} (hs' : 0 < s')
    (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ)
    (hreg : ∀ p, (IK Sf k).P.gs * (IK Sf k).AH.r (Φ p).1.2 ≤ 2 * Scales.rc (IK Sf k).P ∧
      s' ≤ (IK Sf k).P.gs * (IK Sf k).AH.r (Φ p).1.2)
    (hA : RefPhi (phiProd (IK Sf k).P (IK Sf k).AH) Φ s' A) :
    ContDiff ℝ ∞ (coRA_G Sf k F Φ s') ∧
      ∀ q ∈ ball (0 : E7) 1, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (coRA_G Sf k F Φ s') q‖ ≤ |Sf.K A| * |(Sf.S k).err| := by
  have hf0 : ContMDiff 𝓘₇ 𝓘₇ ∞ (coreMap (IK Sf k) F) := coreMap_smooth _ F
  have hωsm : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap (IK Sf k) F) (Sf.S k).φ) :=
    (Sf.S k).smooth.mpullback hf0
  have hcd : ContDiff ℝ ∞ (coRA_G Sf k F Φ s') := by
    have h1 := reading_cd_top Φ hΦ _ hωsm
    have h2 := reading_cd_top Φ hΦ _ (phiProd_smooth (IK Sf k).P (IK Sf k).AH)
    exact (h1.sub h2).const_smul _
  refine ⟨hcd, ?_⟩
  have hreg' : ∀ p ∈ ball (0 : E7) 1, (IK Sf k).P.gs * (IK Sf k).AH.r (Φ p).1.2 ≤ 2 * Scales.rc (IK Sf k).P ∧
      s' ≤ max (IK Sf k).P.gs ((IK Sf k).P.gs * (IK Sf k).AH.r (Φ p).1.2) :=
    fun p _ => ⟨(hreg p).1, (hreg p).2.trans (le_max_right _ _)⟩
  have hcl := (Sf.S k).close3 F Φ s' A hs' hΦ hreg' hA.2.1 (fun p hp v => (hA.2.2 p hp).2 v)
    (fun p hp => (hA.2.2 p hp).1)
  have hcl' : holderENormOn 3 0 (ball 0 1) (coRA_G Sf k F Φ s') ≤ ENNReal.ofReal (|Sf.K A| * |(Sf.S k).err|) := by
    refine hcl.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← abs_mul]; exact le_abs_self _
  intro q hq j hj
  exact AtlasCpt16.jets_of_holder (by positivity) hcl' j hj q hq

/-- Readings only depend on the germ of the chart. -/
theorem crA_reading_congr {X : Type} [TopologicalSpace X] [ChartedSpace E7 X] {k : ℕ} {f g : E7 → X}
    (u : TauCeti.RoughForm 𝓘₇ X ℝ k) {x : E7} (h : f =ᶠ[𝓝 x] g) : chartReading f u x = chartReading g u x := by
  unfold chartReading
  rw [h.mfderiv_eq]
  have e : f x = g x := h.eq_of_nhds
  congr 1
  rw [e]

/-- The numbers: `b(1 + Λ + 2Λ²) ≤ 4Cf³(R+1)⁵` for `b = Cf(R+1)`, `Λ = Cf(R+1)²`. -/
theorem crA_poly {Cf u : ℝ} (hC : 1 ≤ Cf) (hu : 1 ≤ u) :
    Cf * u * (1 + Cf * u ^ 2 + 2 * (Cf * u ^ 2) ^ 2) ≤ 4 * Cf ^ 3 * u ^ 5 := by
  have hu2 : 1 ≤ u ^ 2 := one_le_pow₀ hu
  have hC2 : Cf ≤ Cf ^ 2 := by nlinarith
  have hx : 1 ≤ Cf * u ^ 2 := by nlinarith
  have h1 : 1 ≤ (Cf * u ^ 2) ^ 2 := one_le_pow₀ hx
  have h2 : Cf * u ^ 2 ≤ (Cf * u ^ 2) ^ 2 := by nlinarith
  have hsum : 1 + Cf * u ^ 2 + 2 * (Cf * u ^ 2) ^ 2 ≤ 4 * (Cf * u ^ 2) ^ 2 := by linarith
  have hpos : 0 ≤ Cf * u := by positivity
  calc Cf * u * (1 + Cf * u ^ 2 + 2 * (Cf * u ^ 2) ^ 2) ≤ Cf * u * (4 * (Cf * u ^ 2) ^ 2) := by gcongr
    _ = 4 * Cf ^ 3 * u ^ 5 := by ring

set_option maxHeartbeats 2000000 in
/-- **CR3 `coC_corr_small'`** (statement of `coC_corr_small` plus `hc4`). -/
theorem coC_corr_small' (hI : FamilyScales Is) (_hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∀ Cy : ℝ, ∃ (N₁ : ℕ) (Cr : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ (chartY : Yc.ah.Y → E4 → Yc.ah.Y) (hc : GoodChartY Yc.ah Cy chartY),
      (∀ y, ∀ j, 1 ≤ j → j ≤ 3 → ∀ w ∈ ball (0 : E4) 1,
        ‖iteratedFDeriv ℝ j (fun w => hHat Yc.ah (Yc.ah.r (chartY y w))) w‖ ≤ Cy) →
      ∀ k (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH),
      (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) ≤ (Sf.datum hI k).LT / 32 →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ coRX Sf k → coK hI Sf k F q * R < 1 →
        ∀ t₀ : EuclideanSpace ℝ (Fin 3), ‖t₀‖ ≤ R → ∀ y : Yc.ah.Y, Yc.ah.r y ≤ R →
          ContDiff ℝ 2
            (fun p ↦ ((Sf.datum hI k).ρ (Sf.coreMapD hI k F q))⁻¹ ^ 3 •
              chartReading (fun p : E7 ↦ (coPsiC hI Sf Yc hY k F q R) (t₀ + tProj p)
                ((coMC Yc chartY hc R).chartY y (wProj p))) (Sf.datum hI k).φ p -
              (coS hI Sf k F q)⁻¹ ^ 3 • chartReading (coPhiHatC hI Sf Yc hY k F q R chartY t₀ y)
                (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p) ∧
          holderENormOn 1 α₀ (ball 0 (1 / 2))
            (fun p ↦ ((Sf.datum hI k).ρ (Sf.coreMapD hI k F q))⁻¹ ^ 3 •
              chartReading (fun p : E7 ↦ (coPsiC hI Sf Yc hY k F q R) (t₀ + tProj p)
                ((coMC Yc chartY hc R).chartY y (wProj p))) (Sf.datum hI k).φ p -
              (coS hI Sf k F q)⁻¹ ^ 3 • chartReading (coPhiHatC hI Sf Yc hY k F q R chartY t₀ y)
                (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p) ≤ ENNReal.ofReal (Cr * coErr Sf k) := by
  intro Cy
  obtain ⟨A₀, hA₀, hRef⟩ := crC_endRef Yc
  obtain ⟨Cf, hCf1, hfac⟩ := crC_factor hI Yc hY Cy
  obtain ⟨N₁, hN₁⟩ := coRA_eps_small hI (ε₀ := 1 / 1000) (by norm_num)
  set X : ℝ := 4 * Cf ^ 3 * ((((3 : ℕ) : ℝ) + 3) ^ 2 * (1 + Cf) ^ (3 + 2)) * (|K A₀| * |C|) with hX
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  refine ⟨N₁, 256 * X, ?_⟩
  intro Sf hT chartY hc hc4 k F q hρ R hRlo hRX hκR t₀ ht₀ y hy
  obtain ⟨hSC, hSK, -, hNN⟩ := hT
  set s := (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) with hs_def
  set ε' := Scales.ε (Is (k + Sf.N₀)).P with hε'
  have hs0 : 0 < s := (Sf.datum hI k).ρ_pos _
  have hR4 : 4 < R := by unfold modelRlo at hRlo; linarith [Yc.ah.two_lt_R₁]
  have hR1 : 1 ≤ R := by linarith
  have hεs := hN₁ Sf hNN k
  have hRX' : R ≤ ε'⁻¹ ^ (1 / 8 : ℝ) := hRX
  obtain ⟨-, -, -, hε0, hε1⟩ := coRA_tail_ineq (Is (k + Sf.N₀)).P (hI.r1_eq (k + Sf.N₀)) hεs hR1 hRX'
  have hf0 : ContMDiff 𝓘₇ 𝓘₇ ∞ (coreMap (Is (k + Sf.N₀)) F) := coreMap_smooth _ F
  set Phat := coPhiHatC hI Sf Yc hY k F q R chartY t₀ y with hPhat
  have hHs : ContMDiff 𝓘₇ 𝓘₇ ∞ Phat := crC_hat_smooth hI Sf Yc hY chartY hc k F q hρ R hRlo hκR t₀ y hy
  set ωF := TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap (Is (k + Sf.N₀)) F) (Sf.S k).φ with hωF
  have hcomp : ∀ p, chartReading (fun p : E7 ↦ (coPsiC hI Sf Yc hY k F q R) (t₀ + tProj p)
      ((coMC Yc chartY hc R).chartY y (wProj p))) (Sf.datum hI k).φ p = chartReading Phat ωF p := fun p =>
    apa_reading_comp (Sf.datum hI k).toSevenManifold (Sf.coreMapD hI k F) hf0 Phat hHs (Sf.datum hI k).φ p
  set Dfun : E7 → Alt 3 := fun p ↦ s⁻¹ ^ 3 • chartReading (fun p : E7 ↦ (coPsiC hI Sf Yc hY k F q R) (t₀ + tProj p)
      ((coMC Yc chartY hc R).chartY y (wProj p))) (Sf.datum hI k).φ p -
    s⁻¹ ^ 3 • chartReading Phat (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p with hD
  have hωsm : TauCeti.IsSmoothForm 𝓘₇ ∞ ωF := (Sf.S k).smooth.mpullback hf0
  have hDcd : ContDiff ℝ 2 Dfun := by
    have e : Dfun = fun p ↦ s⁻¹ ^ 3 • chartReading Phat ωF p -
        s⁻¹ ^ 3 • chartReading Phat (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p := by
      funext p; simp only [hD, hcomp p]
    rw [e]
    have h1 := reading_cd_top Phat hHs _ hωsm
    have h2 := reading_cd_top Phat hHs _ (phiProd_smooth (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH)
    exact ((h1.const_smul (s⁻¹ ^ 3)).sub (h2.const_smul (s⁻¹ ^ 3))).of_le (by simp)
  set E : ℝ := |Sf.K A₀| * |(Sf.S k).err| with hE
  set E' : ℝ := (((3 : ℕ) : ℝ) + 3) ^ 2 * (1 + Cf) ^ (3 + 2) * E with hE'
  have hhold : holderENormOn 1 α₀ (ball 0 (1 / 2)) Dfun ≤
      ENNReal.ofReal (Cf * (R + 1) * (1 + Cf * (R + 1) ^ 2 + 2 * (Cf * (R + 1) ^ 2) ^ 2) * E') := by
    refine crA_transfer_holder' alpha0_le_one hDcd (by positivity) (by positivity) fun p hp => ?_
    obtain ⟨n₀, north, x₀, ψ₀, se, L, c, pw, hEP, -, hpw, hpw0, hpwj, hwL, hLn, hpull, heq⟩ :=
      hfac Sf chartY hc hc4 k F q hρ R hRlo hκR t₀ ht₀ y hy p hp
    have hse0 : 0 < se := hEP.1
    set Φh := crEnd (Is (k + Sf.N₀)) q n₀ north x₀ ψ₀ se with hΦh
    obtain ⟨hΦhs, hreg, hRefA⟩ := hRef (Is (k + Sf.N₀)) (hY _) q n₀ north x₀ ψ₀ se hEP
    obtain ⟨hGcd, hGj⟩ := crA_G_close Sf k F Φh hse0 hΦhs hreg hRefA
    set G := coRA_G Sf k F Φh se with hG
    have hpw3 : ContDiff ℝ 3 pw := hpw.of_le (by simp)
    have hG2 : ContDiff ℝ 2 G := hGcd.of_le (by simp)
    refine ⟨(se / s) • L, L, c, fun u => pullAlt (fderiv ℝ pw u) (G (pw u)), crA_pull_contDiff hG2 hpw3,
      ?_, hLn, ?_, ?_⟩
    · simpa [coS] using hpull
    · -- the local representation
      have hcont : Continuous fun v => ‖pw (L v + c)‖ :=
        (hpw.continuous.comp (L.continuous.add continuous_const)).norm
      have hU : IsOpen {v : E7 | ‖pw (L v + c)‖ < 1} := isOpen_lt hcont continuous_const
      have hpU : p ∈ {v : E7 | ‖pw (L v + c)‖ < 1} := by
        show ‖pw (L p + c)‖ < 1
        rw [hpw0, norm_zero]; norm_num
      filter_upwards [hU.mem_nhds hpU] with q' hq'
      have hloc : Phat =ᶠ[𝓝 q'] (fun v => Φh (pw (L v + c))) := by
        filter_upwards [hU.mem_nhds hq'] with v hv
        exact heq v (le_of_lt hv)
      have haff : HasFDerivAt (fun v => L v + c) L q' := L.hasFDerivAt.add_const c
      have hpwd : HasFDerivAt pw (fderiv ℝ pw (L q' + c)) (L q' + c) :=
        ((hpw.differentiable (by simp)) _).hasFDerivAt
      have hcompd : HasFDerivAt (fun v => pw (L v + c)) ((fderiv ℝ pw (L q' + c)).comp L) q' :=
        hpwd.comp q' haff
      have hmd : MDifferentiableAt 𝓘₇ 𝓘₇ Φh (pw (L q' + c)) := (hΦhs.mdifferentiable (by simp)) _
      have hr : ∀ (om : TauCeti.RoughForm 𝓘₇ (CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) ℝ 3),
          chartReading Phat om q' =
            pullAlt L (pullAlt (fderiv ℝ pw (L q' + c)) (chartReading Φh om (pw (L q' + c)))) := by
        intro om
        rw [crA_reading_congr om hloc,
          reading_comp_at Φh om (fun v => pw (L v + c)) q' hcompd.differentiableAt hmd, hcompd.fderiv,
          pullAlt_comp]
      simp only [hD]
      rw [hcomp q', hr, hr]
      set A' := fderiv ℝ pw (L q' + c) with hA'
      set X' := chartReading Φh ωF (pw (L q' + c)) with hX'
      set Y' := chartReading Φh (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) (pw (L q' + c)) with hY'
      have hlin : pullAlt A' (se⁻¹ ^ 3 • (X' - Y')) = se⁻¹ ^ 3 • (pullAlt A' X' - pullAlt A' Y') := by
        rw [← pullCLM_apply, map_smul, map_sub, pullCLM_apply, pullCLM_apply]
      have hGv : G (pw (L q' + c)) = se⁻¹ ^ 3 • (X' - Y') := rfl
      rw [hGv, hlin]
      have h := coRA_rescale L (pullAlt A' X') (pullAlt A' Y') hs0.ne' hse0.ne'
      convert h using 1
      exact (smul_sub _ _ _).symm
    · intro j hj
      have hw0 : ‖wProj (L p + c)‖ < 1 := by
        rw [hwL]
        have := norm_wProj_le p
        rw [mem_ball_zero_iff] at hp
        linarith
      have h := crA_pull_jets (k := 3) hG2 hpw3 (L p + c) (E := E) (Cπ := Cf)
        (fun i hi => by rw [hpw0]; exact hGj 0 (by simp) i (by omega))
        (fun i h1 h3 => hpwj i h1 h3 _ hw0) j hj
      exact h
  -- the numbers
  have hlog : 0 ≤ Real.log (1 / ε') := Real.log_nonneg (by rw [le_div_iff₀ hε0, one_mul]; exact hε1)
  have herr : |(Sf.S k).err| = |C| * (ε' * Real.log (1 / ε')) := by
    rw [Sf.err_eq k, hSC, mul_assoc, abs_mul, abs_of_nonneg (mul_nonneg hε0.le hlog)]
  have hKA : Sf.K A₀ = K A₀ := by rw [hSK]
  have hcoErr : coErr Sf k = ε' ^ (1 / 4 : ℝ) := by simp only [coErr, coRatio, hε', Scales.ε]
  have hpoly := crA_poly hCf1 (show (1 : ℝ) ≤ R + 1 by linarith)
  have harith := crA_final_arith hε0 hε1 hR1 hRX'
  refine ⟨hDcd, ?_⟩
  show holderENormOn 1 α₀ (ball 0 (1 / 2)) Dfun ≤ _
  refine hhold.trans (ENNReal.ofReal_le_ofReal ?_)
  have hE'v : E' = (((3 : ℕ) : ℝ) + 3) ^ 2 * (1 + Cf) ^ (3 + 2) * (|K A₀| * |C|) * (ε' * Real.log (1 / ε')) := by
    rw [hE', hE, herr, hKA]; ring
  have hE'0 : 0 ≤ E' := by rw [hE'v]; positivity
  have hM0 : 0 ≤ (((3 : ℕ) : ℝ) + 3) ^ 2 * (1 + Cf) ^ (3 + 2) * (|K A₀| * |C|) := by positivity
  calc Cf * (R + 1) * (1 + Cf * (R + 1) ^ 2 + 2 * (Cf * (R + 1) ^ 2) ^ 2) * E'
      ≤ 4 * Cf ^ 3 * (R + 1) ^ 5 * E' := by gcongr
    _ = X * ((R + 1) ^ 5 * (ε' * Real.log (1 / ε'))) := by rw [hE'v, hX]; ring
    _ ≤ X * (256 * ε' ^ (1 / 4 : ℝ)) := by gcongr
    _ = 256 * X * coErr Sf k := by rw [hcoErr]; ring

end CrudeA3
end Approx
end EinsteinSmallDiameter
