import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingAux1
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingAux3
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingAux4
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingAux5
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingAux6

/-!
# AtlasModelsCoreReadingAux7: assembly of `coH_reading` (from the lemmas)

`coH_reading'` has the statement of the lemma `coH_reading` (`AtlasModelsCoreReading.lean`). Proof:
at every point `p` of `B(0,1/2)` re-centre at `τ = tProj p`: the model chart is `Φ̂_τ ∘ (L_τ · + c_τ)` (`coRA_chart_eq`,
group law), `Φ̂_τ` the unsheared unit chart at scale `g_s/a` (`coRA_hat_props`: smooth, in `{g_s r_Y < r_c}`, `RefPhi`), so
`ApproxSolution.close3` bounds the jets of `G = (g_s/a)⁻³ Φ̂_τ^*(φ_app − φ_prod)` on `B(0,1)` by `|K(A)||err|`
(`coRA_G_close`); `s⁻³Ψ^*(φ_app − φ_prod) = pullAlt ((κ/a) L_τ) (G (L_τ · + c_τ))` with `‖(κ/a)L_τ‖ ≤ 1 + |e| ≤ 2`,
`‖L_τ‖ ≤ 2aR` (`coRA_lin_norm`, `coRA_shear_le`) and `L_τ p + c_τ ∈ B(0,1/2)` (`coRA_lin_anchor`); `coRA_transfer_holder`
gives the `C^{1,α}` bound on the whole ball (no covering); `coRA_prod_reading` bounds `s⁻³Ψ^*φ_prod − coreReading`;
`coRA_final_arith` is the exponent count.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace CoreReadingA7

open Construction Existence Nil Models Construction.AHEndModel Phi1RR2 AtlasCpt15 AtlasCpt23
  CoreReadingA1 CoreReadingA2 CoreReadingA3 CoreReadingA4 CoreReadingA5 CoreReadingA6

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

/-- Rescaling of a transferred difference: `s⁻³ (B^*X − B^*Y) = (ν B)^*(s'⁻³(X − Y))` for `ν = s'/s`. -/
theorem coRA_rescale (B : E7 →L[ℝ] E7) (X Y : Alt 3) {s s' : ℝ} (hs : s ≠ 0) (hs' : s' ≠ 0) :
    s⁻¹ ^ 3 • (pullAlt B X - pullAlt B Y) = pullAlt ((s' / s) • B) (s'⁻¹ ^ 3 • (X - Y)) := by
  have hlin : pullAlt B (s'⁻¹ ^ 3 • (X - Y)) = s'⁻¹ ^ 3 • (pullAlt B X - pullAlt B Y) := by
    rw [← pullCLM_apply, map_smul, map_sub, pullCLM_apply, pullCLM_apply]
  rw [pullAlt_smul', hlin, smul_smul]
  congr 1
  field_simp

theorem coRA_poly {a R : ℝ} (h1 : 1 ≤ a * R) :
    2 ^ 3 * (1 + 2 * a * R + 2 * (2 * a * R) ^ 2) ≤ 88 * a ^ 2 * R ^ 2 := by
  have e : 88 * a ^ 2 * R ^ 2 = 88 * (a * R) ^ 2 := by ring
  have e2 : 2 ^ 3 * (1 + 2 * a * R + 2 * (2 * a * R) ^ 2) = 8 + 16 * (a * R) + 64 * (a * R) ^ 2 := by ring
  rw [e, e2]; nlinarith

theorem coRA_poly_nonneg {a R : ℝ} (h : 0 ≤ a * R) : 0 ≤ 2 ^ 3 * (1 + 2 * a * R + 2 * (2 * a * R) ^ 2) := by
  have e2 : 2 ^ 3 * (1 + 2 * a * R + 2 * (2 * a * R) ^ 2) = 8 + 16 * (a * R) + 64 * (a * R) ^ 2 := by ring
  rw [e2]; positivity

set_option maxHeartbeats 1000000 in
/-- **`coH_reading` (proved from the lemmas of `AtlasModelsCoreReadingAux3/5/6`).** -/
theorem coH_reading' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∀ Cy : ℝ, ∃ (N₁ : ℕ) (Cr : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ (chartY : Yc.ah.Y → E4 → Yc.ah.Y) (hc : GoodChartY Yc.ah Cy chartY),
      ∀ k (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH),
      (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) ≤ (Sf.datum hI k).LT / 32 →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ coRX Sf k →
      1 ≤ coK hI Sf k F q * R →
      ∀ ε : ℝ, Cr * coErr Sf k ≤ ε →
        ∀ t₀ : EuclideanSpace ℝ (Fin 3), ‖t₀‖ ≤ R → ∀ y : Yc.ah.Y, Yc.ah.r y ≤ R →
          holderENormOn 1 α₀ (ball 0 (1 / 2))
            (fun p ↦ ((Sf.datum hI k).ρ (Sf.coreMapD hI k F q))⁻¹ ^ 3 • chartReading (fun p : E7 ↦ (coPsiH hI Sf Yc hY k F q) (t₀ + tProj p) ((coMH hI Sf Yc k F q chartY hc).chartY y (wProj p))) (Sf.datum hI k).φ p - coreReading (coMH hI Sf Yc k F q chartY hc) y p) ≤
              ENNReal.ofReal ε := by
  intro Cy
  obtain ⟨A, hA0, hprops⟩ := coRA_hat_props Cy
  obtain ⟨Cg, hCg0, hprod⟩ := coRA_prod_reading hI Yc hY Cy
  obtain ⟨N₁, hN₁⟩ := coRA_eps_small hI (ε₀ := 1 / 1000) (by norm_num)
  set a := coRA_a Cy with ha_def
  have ha1 : 1 ≤ a := coRA_a_ge Cy
  have ha0 : 0 < a := coRA_a_pos Cy
  set X : ℝ := 88 * a ^ 2 * (|K A| * |C|) with hX
  refine ⟨N₁, 4 * X + 2 * Cg, ?_⟩
  intro Sf hT chartY hc k F q _hρ R _hRlo hRX hκR ε hε t₀ ht₀ y hy
  obtain ⟨hSC, hSK, -, hNN⟩ := hT
  set s := (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) with hs_def
  set ε' := Scales.ε (Is (k + Sf.N₀)).P with hε'
  have hsg : (Is (k + Sf.N₀)).P.gs ≤ s := coRA_s_ge hI Sf k _
  have hg0 := (Is (k + Sf.N₀)).P.gs_pos
  have hs0 : 0 < s := lt_of_lt_of_le hg0 hsg
  have hκdef : coK hI Sf k F q = (Is (k + Sf.N₀)).P.gs / s := rfl
  rw [hκdef] at hκR
  have hκ1 : (Is (k + Sf.N₀)).P.gs / s ≤ 1 := (div_le_one hs0).2 hsg
  have hκ0 : 0 < (Is (k + Sf.N₀)).P.gs / s := div_pos hg0 hs0
  have hR0 : 0 < R := by
    by_contra h
    push Not at h
    nlinarith
  have hR1 : 1 ≤ R := by nlinarith
  have hsR : s / (Is (k + Sf.N₀)).P.gs ≤ R := by
    rw [div_le_iff₀ hg0]
    have := (le_div_iff₀ hs0).1 (show 1 ≤ (Is (k + Sf.N₀)).P.gs * R / s by rw [div_mul_eq_mul_div] at hκR; exact hκR)
    linarith
  have hεs := hN₁ Sf hNN k
  have hRX' : R ≤ ε'⁻¹ ^ (1 / 8 : ℝ) := hRX
  obtain ⟨hrc, hr1, hgLT, hε0, hε1⟩ := coRA_tail_ineq (Is (k + Sf.N₀)).P (hI.r1_eq (k + Sf.N₀)) hεs hR1 hRX'
  -- the `Y`-chart over `(Is (k + Sf.N₀)).AH`
  obtain ⟨hgood, hcast, hrcast⟩ := coRA_good_cast (hY (k + Sf.N₀)) hc
  set gY : E4 → (Is (k + Sf.N₀)).AH.Y := fun w ↦ ycast (hY (k + Sf.N₀)).symm (chartY y w) with hgY_def
  have hgY : gY = (fun y w ↦ ycast (hY (k + Sf.N₀)).symm (chartY (ycast (hY (k + Sf.N₀)) y) w)) (ycast (hY (k + Sf.N₀)).symm y) := hcast y
  beta_reduce at hgY
  have hy' : (Is (k + Sf.N₀)).AH.r (ycast (hY (k + Sf.N₀)).symm y) ≤ R := by rw [hrcast]; exact hy
  set Ψ := coRA_chart (Is (k + Sf.N₀)) q q.1.1 s t₀ gY with hΨ_def
  set ωF := TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap (Is (k + Sf.N₀)) F) (Sf.S k).φ with hωF
  have hf0 : ContMDiff 𝓘₇ 𝓘₇ ∞ (coreMap (Is (k + Sf.N₀)) F) := coreMap_smooth _ F
  -- data of the re-centred chart at `τ`
  set eS : EuclideanSpace ℝ (Fin 3) → ℝ := fun τ ↦ s * (t₀ + τ) 1 * (Is (k + Sf.N₀)).P.LT / ((Is (k + Sf.N₀)).P.L2 * (Is (k + Sf.N₀)).P.L3) with heS
  set μ : ℝ := a * s / (Is (k + Sf.N₀)).P.gs with hμ
  set Lτ : EuclideanSpace ℝ (Fin 3) → E7 →L[ℝ] E7 := fun τ ↦ coRA_lin μ 1 (eS τ) with hLτ
  set cτ : EuclideanSpace ℝ (Fin 3) → E7 := fun τ ↦ -(Lτ τ (coRA_emb τ)) with hcτ
  set Φh : EuclideanSpace ℝ (Fin 3) → E7 → CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH :=
    fun τ ↦ coRA_hat (Is (k + Sf.N₀)) q (nMul q.1.1 (nScale (Is (k + Sf.N₀)).P s (t₀ + τ))) gY a with hΦh
  set Gτ : EuclideanSpace ℝ (Fin 3) → E7 → Alt 3 := fun τ ↦ coRA_G Sf k F (Φh τ) ((Is (k + Sf.N₀)).P.gs / a) with hGτ
  have hsa0 : 0 < (Is (k + Sf.N₀)).P.gs / a := div_pos hg0 ha0
  have hsag : (Is (k + Sf.N₀)).P.gs / a ≤ (Is (k + Sf.N₀)).P.gs := div_le_self hg0.le ha1
  have hΦprops : ∀ τ, ContMDiff 𝓘₇ 𝓘₇ ∞ (Φh τ) ∧
      ContDiff ℝ ∞ (Gτ τ) ∧ ∀ q' ∈ ball (0 : E7) 1, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (Gτ τ) q'‖ ≤ |Sf.K A| * |(Sf.S k).err| := by
    intro τ
    obtain ⟨hsm, hreg, hRef⟩ := hprops (Is (k + Sf.N₀)) _ hgood q (nMul q.1.1 (nScale (Is (k + Sf.N₀)).P s (t₀ + τ)))
      (ycast (hY (k + Sf.N₀)).symm y) R hy' hrc hr1 hgLT
    rw [← hgY] at hsm hreg hRef
    obtain ⟨h1, h2⟩ := coRA_G_close Sf k F (Φh τ) hsa0 hsag hsm hreg hRef
    exact ⟨hsm, h1, h2⟩
  have hΨeq : ∀ τ, Ψ = fun p ↦ Φh τ (Lτ τ p + cτ τ) := fun τ ↦
    coRA_chart_eq (Is (k + Sf.N₀)) q q.1.1 s a ha0.ne' t₀ τ gY
  have haff : ∀ τ (p : E7), HasFDerivAt (fun p ↦ Lτ τ p + cτ τ) (Lτ τ) p := fun τ p ↦
    (Lτ τ).hasFDerivAt.add_const _
  have hΨsm : ContMDiff 𝓘₇ 𝓘₇ ∞ Ψ := by
    rw [hΨeq 0]
    exact (hΦprops 0).1.comp (((Lτ 0).contDiff.add contDiff_const).contMDiff)
  -- the difference `D = s⁻³ Ψ^*(φ_app − φ_prod)` and its representation at every `τ`
  set D : E7 → Alt 3 := fun p ↦ s⁻¹ ^ 3 • chartReading (fun p : E7 ↦ (coPsiH hI Sf Yc hY k F q) (t₀ + tProj p)
      ((coMH hI Sf Yc k F q chartY hc).chartY y (wProj p))) (Sf.datum hI k).φ p -
    s⁻¹ ^ 3 • chartReading Ψ (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p with hD
  have hrepr : ∀ τ, D = fun p ↦ pullAlt (((Is (k + Sf.N₀)).P.gs / s / a) • Lτ τ) (Gτ τ (Lτ τ p + cτ τ)) := by
    intro τ
    funext p
    have hcomp : chartReading (fun p : E7 ↦ (coPsiH hI Sf Yc hY k F q) (t₀ + tProj p)
        ((coMH hI Sf Yc k F q chartY hc).chartY y (wProj p))) (Sf.datum hI k).φ p = chartReading Ψ ωF p :=
      apa_reading_comp (Sf.datum hI k).toSevenManifold (Sf.coreMapD hI k F) hf0 Ψ hΨsm (Sf.datum hI k).φ p
    have hmd : MDifferentiableAt 𝓘₇ 𝓘₇ (Φh τ) (Lτ τ p + cτ τ) :=
      ((hΦprops τ).1.mdifferentiable (by simp)) _
    have hr : ∀ (om : TauCeti.RoughForm 𝓘₇ (CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) ℝ 3),
        chartReading Ψ om p = pullAlt (Lτ τ) (chartReading (Φh τ) om (Lτ τ p + cτ τ)) := by
      intro om
      rw [hΨeq τ, reading_comp_at (Φh τ) om (fun p ↦ Lτ τ p + cτ τ) p (haff τ p).differentiableAt hmd,
        (haff τ p).fderiv]
    simp only [hD, hGτ, coRA_G]
    have e1 : (Is (k + Sf.N₀)).P.gs / s / a = ((Is (k + Sf.N₀)).P.gs / a) / s := by ring
    rw [hcomp, hr, hr, e1]
    have h := coRA_rescale (Lτ τ) (chartReading (Φh τ) ωF (Lτ τ p + cτ τ))
      (chartReading (Φh τ) (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) (Lτ τ p + cτ τ)) hs0.ne' hsa0.ne'
    convert h using 1
    exact (smul_sub _ _ _).symm
  -- `C^{1,α}` of `D` by the transfer lemma
  set E : ℝ := |Sf.K A| * |(Sf.S k).err| with hE
  have hDcd : ContDiff ℝ 2 D := by
    rw [hrepr 0]
    have hG : ContDiff ℝ 2 (Gτ 0) := ((hΦprops 0).2.1).of_le (by simp)
    exact (pullCLM (((Is (k + Sf.N₀)).P.gs / s / a) • Lτ 0) : Alt 3 →L[ℝ] Alt 3).contDiff.comp
      (hG.comp ((Lτ 0).contDiff.add contDiff_const))
  have hDhold : holderENormOn 1 α₀ (ball 0 (1 / 2)) D ≤
      ENNReal.ofReal (2 ^ 3 * (1 + 2 * a * R + 2 * (2 * a * R) ^ 2) * E) := by
    refine coRA_transfer_holder (by norm_num [α₀]) hDcd (by norm_num) (by positivity) fun p hp => ?_
    set τ := tProj p with hτ
    have hp' : ‖p‖ < 1 / 2 := mem_ball_zero_iff.1 hp
    have hτn : ‖τ‖ ≤ ‖p‖ := coRA_tProj_norm_le p
    have ht1 : |(t₀ + τ) 1| ≤ R + 1 := by
      have h1 : ‖(t₀ + τ) 1‖ ≤ ‖t₀ + τ‖ := PiLp.norm_apply_le (t₀ + τ) 1
      rw [Real.norm_eq_abs] at h1
      have h2 := norm_add_le t₀ τ
      linarith
    have he : |eS τ| ≤ 1 := coRA_shear_le (Is (k + Sf.N₀)).P hsg hκR ht1 hεs hR1 hRX'
    have hμ1 : 1 ≤ μ := by
      rw [hμ, le_div_iff₀ hg0, one_mul]; nlinarith
    have hμR : μ ≤ a * R := by
      rw [hμ, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hsR ha0.le
    have hmax : max |(1 : ℝ)| (|μ| * (1 + |eS τ|)) = μ * (1 + |eS τ|) := by
      rw [abs_one, abs_of_pos (by linarith : (0 : ℝ) < μ)]
      exact max_eq_right (by nlinarith [abs_nonneg (eS τ)])
    have hLn : ‖Lτ τ‖ ≤ μ * (1 + |eS τ|) := (coRA_lin_norm μ 1 (eS τ)).trans hmax.le
    have hG2 : ContDiff ℝ 2 (Gτ τ) := ((hΦprops τ).2.1).of_le (by simp)
    refine ⟨((Is (k + Sf.N₀)).P.gs / s / a) • Lτ τ, Lτ τ, cτ τ, Gτ τ, hG2,
      ?_, ?_, hrepr τ, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have e1 : (Is (k + Sf.N₀)).P.gs / s / a * (μ * (1 + |eS τ|)) = 1 + |eS τ| := by
        rw [hμ]; field_simp
      calc (Is (k + Sf.N₀)).P.gs / s / a * ‖Lτ τ‖ ≤ (Is (k + Sf.N₀)).P.gs / s / a * (μ * (1 + |eS τ|)) := by gcongr
        _ = 1 + |eS τ| := e1
        _ ≤ 2 := by linarith
    · calc ‖Lτ τ‖ ≤ μ * (1 + |eS τ|) := hLn
        _ ≤ (a * R) * 2 := by
            apply mul_le_mul hμR (by linarith) (by positivity) (by positivity)
        _ = 2 * a * R := by ring
    · intro j hj
      have hmem : Lτ τ p + cτ τ ∈ ball (0 : E7) 1 := by
        have e2 : Lτ τ p + cτ τ = coRA_lin μ 1 (eS τ) (p - coRA_emb (tProj p)) := by
          rw [map_sub, sub_eq_add_neg]
        rw [e2, mem_ball_zero_iff]
        have := coRA_lin_anchor μ 1 (eS τ) p
        rw [abs_one, one_mul] at this
        linarith
      exact (hΦprops τ).2.2 _ hmem j (by omega)
  -- the `φ_prod` part
  obtain ⟨hPcd, hPh⟩ := hprod Sf chartY hc k F q hsg R (by rw [hκdef]; exact hκR) hrc hr1 t₀ ht₀ y hy
  -- triangle inequality
  have htri := ShellBoundsAux.sba_holder_triangle α₀ (isOpen_ball (x := (0 : E7)) (ε := 1 / 2))
    (f₁ := fun p ↦ s⁻¹ ^ 3 • chartReading (fun p : E7 ↦ (coPsiH hI Sf Yc hY k F q) (t₀ + tProj p)
      ((coMH hI Sf Yc k F q chartY hc).chartY y (wProj p))) (Sf.datum hI k).φ p -
        coreReading (coMH hI Sf Yc k F q chartY hc) y p)
    (f₂ := fun p ↦ s⁻¹ ^ 3 • chartReading Ψ (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p -
        coreReading (coMH hI Sf Yc k F q chartY hc) y p) (D := D)
    ((hPcd.add (hDcd.of_le (by norm_num)).contDiffOn).congr (fun p _ ↦ by simp only [hD]; abel))
    (hDcd.of_le (by norm_num)).contDiffOn (fun p _ ↦ by simp only [hD]; abel)
  refine htri.trans ?_
  -- the numbers
  have hlog : 0 ≤ Real.log (1 / ε') := Real.log_nonneg (by rw [le_div_iff₀ hε0, one_mul]; exact hε1)
  have herr : |(Sf.S k).err| = |C| * (ε' * Real.log (1 / ε')) := by
    rw [Sf.err_eq k, hSC, mul_assoc, abs_mul, abs_of_nonneg (mul_nonneg hε0.le hlog)]
  have hKA : Sf.K A = K A := by rw [hSK]
  have hEval : E = |K A| * |C| * (ε' * Real.log (1 / ε')) := by
    rw [hE, herr, hKA]; ring
  have hpoly : 2 ^ 3 * (1 + 2 * a * R + 2 * (2 * a * R) ^ 2) ≤ 88 * a ^ 2 * R ^ 2 := by
    exact coRA_poly (one_le_mul_of_one_le_of_one_le ha1 hR1)
  have hfin := coRA_final_arith hε0 hε1 hR1 hRX' (X := X) (Y := Cg) (by positivity) hCg0
  have hcoErr : coErr Sf k = ε' ^ (1 / 4 : ℝ) := by simp only [coErr, coRatio, hε', Scales.ε]
  refine (add_le_add hPh hDhold).trans ?_
  have hn1 : 0 ≤ Cg * (ε' * (R + 1)) := mul_nonneg hCg0 (mul_nonneg hε0.le (by linarith))
  have hn2 : 0 ≤ 2 ^ 3 * (1 + 2 * a * R + 2 * (2 * a * R) ^ 2) * E :=
    mul_nonneg (coRA_poly_nonneg (mul_pos ha0 hR0).le) (by positivity)
  rw [← ENNReal.ofReal_add hn1 hn2]
  refine ENNReal.ofReal_le_ofReal ?_
  have hEnn : 0 ≤ |K A| * |C| * (ε' * Real.log (1 / ε')) := by positivity
  calc Cg * (ε' * (R + 1)) + 2 ^ 3 * (1 + 2 * a * R + 2 * (2 * a * R) ^ 2) * E
      ≤ Cg * (ε' * (R + 1)) + 88 * a ^ 2 * R ^ 2 * (|K A| * |C| * (ε' * Real.log (1 / ε'))) := by
        rw [hEval]; gcongr
    _ = X * (R ^ 2 * (ε' * Real.log (1 / ε'))) + Cg * (ε' * (R + 1)) := by rw [hX]; ring
    _ ≤ (4 * X + 2 * Cg) * ε' ^ (1 / 4 : ℝ) := hfin
    _ = (4 * X + 2 * Cg) * coErr Sf k := by rw [hcoErr]
    _ ≤ ε := hε

end CoreReadingA7
end Approx
end EinsteinSmallDiameter
