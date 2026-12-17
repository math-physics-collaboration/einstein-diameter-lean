import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingCrudeAux2
import EinsteinSmallDiameter.Approx.AtlasRawGeneric

/-!
# AtlasModelsCoreReadingCrudeAux4: (A8) for the crude chart, `co_atlasC'`

`co_atlasC'` is the statement of the lemma `co_atlasC` (`AtlasModelsCoreReadingCrude.lean`) with the extra hypothesis `hc4`
(the order-`1..3` `GoodChartY` conjunct; it is `hc.2.2.2.2.2.2.2`).
Proof: at `p ∈ B(0,1/4)` the crude chart is `Φe ∘ pm` near `p` (`crC_factor`: `pm = π′ ∘ (L · + c)`, `pm p = 0`), `Φe` the
end chart `coreMapD ∘ crEnd` at scale `s_e = θ ρ(Φ p)` with `C³`/positive `φ_app`-readings on `B(0,1)` (`crC_endApp`);
the generic degenerate transition `crA_transition_of_factor` with the FIXED radius `μ = min 1 (κ₀/θ)` (`s_e/ρ(z) = θ`) and
`Λ(r) = Cf⁴(2/r)⁶ ≥ ‖D^i pm‖` (`‖L‖ ≤ Cf(R+1)²`, `R + 1 ≤ 2R ≤ 2/r` since `r ≤ m.κ = 1/R`) gives `τ` on `B(p, r₂ r)`,
`r₂ r = μ/(2Λ(r))`, with `‖D^jτ‖ ≤ 6 C θ (μ/2)^{-2} Λ(r)³`; `atg_holder2_of_jets` gives `CA r = 5·` that.
No lower bound of the weight is used: the factorisation itself puts `Φ p` at radius `λ h_p ≥ λ(R₁ + 1)` (inside `CrEndPt`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
namespace CrudeA4

open Construction Existence Nil Models CoreReadingA1 CrudeA1 CrudeA2

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

/-- Jets of `f ∘ (L · + c)`: `‖D^i‖ ≤ ‖D^i f (L x + c)‖ ‖L‖^i`. -/
theorem crA_iter_affine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E7 → F} {n : ℕ}
    (hf : ContDiff ℝ n f) (L : E7 →L[ℝ] E7) (c x : E7) {i : ℕ} (hi : i ≤ n) :
    ‖iteratedFDeriv ℝ i (fun q => f (L q + c)) x‖ ≤ ‖iteratedFDeriv ℝ i f (L x + c)‖ * ‖L‖ ^ i := by
  set f' : E7 → F := fun q => f (q + c) with hf'
  have hf'c : ContDiff ℝ n f' := hf.comp (contDiff_id.add contDiff_const)
  have e : (fun q => f (L q + c)) = f' ∘ L := by funext q; rfl
  rw [e, L.iteratedFDeriv_comp_right hf'c x (by exact_mod_cast hi)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h4 : iteratedFDeriv ℝ i f' (L x) = iteratedFDeriv ℝ i f (L x + c) :=
    iteratedFDeriv_comp_add_right i c (L x)
  rw [h4]
  simp

/-- **(A8) for the crude chart** (statement of `co_atlasC` plus `hc4`; from `crC_factor`, `crC_endApp`). -/
theorem co_atlasC' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∀ Cy : ℝ, ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∃ cX > 0, ∀ c₀ ∈ Set.Ioc 0 cX, ∀ A : ℝ, 0 < A → ∃ r₂ CA : ℝ → ℝ, (∀ r > 0, 0 < r₂ r) ∧
        ∀ G : HGeometry (Sf.datum hI) α₀, G.c₀ = c₀ →
        (∀ k (x : (Sf.datum hI k).M), ∃ raw, RawChart (Sf.datum hI k) c₀ A x ((G.atlas k).chart x) raw) →
        ∀ (chartY : Yc.ah.Y → E4 → Yc.ah.Y) (hc : GoodChartY Yc.ah Cy chartY),
        (∀ y, ∀ j, 1 ≤ j → j ≤ 3 → ∀ w ∈ ball (0 : E4) 1,
          ‖iteratedFDeriv ℝ j (fun w => hHat Yc.ah (Yc.ah.r (chartY y w))) w‖ ≤ Cy) →
      ∀ k (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH),
      (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) ≤ (Sf.datum hI k).LT / 32 →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ coRX Sf k →
          coK hI Sf k F q * R < 1 →
          CoreAtlasCompat (G.atlas k) (coPsiC hI Sf Yc hY k F q R) (coMC Yc chartY hc R) R r₂ CA := by
  intro Cy
  obtain ⟨N₁, B, hB0, happ⟩ := crC_endApp hI hF Yc hY C K Kt Cp
  obtain ⟨Cf, hCf1, hfac⟩ := crC_factor hI Yc hY Cy
  refine ⟨N₁, fun Sf hT => ⟨1 / 2, by norm_num, fun c₀ hc₀ A hA => ?_⟩⟩
  have hc1 : c₀ < 1 := by linarith [hc₀.2]
  obtain ⟨κ₀, hκ₀, Ct, hCt0, htr⟩ := crA_transition_of_factor c₀ A B hc₀.1 hc1 hA hB0
  set θ : ℝ := crTheta Yc.ah with hθdef
  have h2R := Yc.ah.two_lt_R₁
  have hθ : 0 < θ := by rw [hθdef, crTheta]; positivity
  set μ : ℝ := min 1 (κ₀ / θ) with hμdef
  have hμ0 : 0 < μ := lt_min one_pos (div_pos hκ₀ hθ)
  have hμ1 : μ ≤ 1 := min_le_left _ _
  have hθμ : θ * μ ≤ κ₀ := by
    have : μ ≤ κ₀ / θ := min_le_right _ _
    rw [le_div_iff₀ hθ] at this; linarith
  set Λr : ℝ → ℝ := fun r => Cf ^ 4 * (2 / r) ^ 6 with hΛr
  set Bj : ℝ → ℝ := fun r => 6 * (Ct * θ / (μ / 2) ^ 2) * Λr r ^ 3 with hBj
  refine ⟨fun r => μ / (2 * Λr r), fun r => 5 * Bj r, fun r hr => by simp only [hΛr]; positivity, ?_⟩
  intro G hG hraw chartY hc hc4 k F q hρ R hRlo _hRhi hκR r hr hrκ t₀ ht₀ y hy p hp
  subst hG
  have hR4 : 4 < R := by unfold modelRlo at hRlo; linarith
  have hR0 : 0 < R := by linarith
  have hκm : (coMC Yc chartY hc R).κ = 1 / R :=
    coreMdl_κ _ _ hc (by positivity) (by rw [div_le_one hR0]; linarith)
  rw [hκm] at hrκ
  have hRr : R ≤ 1 / r := by
    rw [le_div_iff₀ hr]; rw [le_div_iff₀ hR0] at hrκ; linarith
  have hch : (coMC Yc chartY hc R).chartY = chartY := rfl
  rw [hch]
  -- the factorisation at `p`
  have hp2 : p ∈ ball (0 : E7) (1 / 2) := ball_subset_ball (by norm_num) hp
  obtain ⟨n₀, north, x₀, ψ₀, se, L, c, pw, hEP, hse, hpw, hpw0, hpwj, hwL, hLn, -, heq⟩ :=
    hfac Sf chartY hc hc4 k F q hρ R hRlo hκR t₀ ht₀ y hy p hp2
  set z := coPsiC hI Sf Yc hY k F q R (t₀ + tProj p) (chartY y (wProj p)) with hz
  set Φe : E7 → (Sf.datum hI k).M := fun v => Sf.coreMapD hI k F (crEnd (Is (k + Sf.N₀)) q n₀ north x₀ ψ₀ se v)
    with hΦe
  set pm : E7 → E7 := fun q' => pw (L q' + c) with hpm
  obtain ⟨hΦsm, hΦcd, hΦj, hΦpos⟩ := happ Sf hT k F q n₀ north x₀ ψ₀ se hEP
  obtain ⟨raw, hrawc⟩ := hraw k z
  have hρz : 0 < (Sf.datum hI k).ρ z := csAux_rho_pos _ z
  have hse0 : 0 < se := hEP.1
  have hseρ : se / (Sf.datum hI k).ρ z = θ := by rw [hse]; field_simp
  have hpm0 : pm p = 0 := hpw0
  have hΦeq : ∀ q' : E7, ‖pm q'‖ ≤ 1 →
      coPsiC hI Sf Yc hY k F q R (t₀ + tProj q') (chartY y (wProj q')) = Φe (pm q') := by
    intro q' hq'
    show Sf.coreMapD hI k F (coPhiHatC hI Sf Yc hY k F q R chartY t₀ y q') = _
    rw [heq q' hq']
  have hΦp : Φe (pm p) = z := by
    rw [← hΦeq p (by rw [hpm0, norm_zero]; norm_num)]
  have hballμ : ball (pm p) μ ⊆ ball (0 : E7) 1 := by
    rw [hpm0]; exact ball_subset_ball hμ1
  -- bounds of `pm`
  have hR1r : R + 1 ≤ 2 / r := by
    have : R + 1 ≤ 2 * R := by linarith
    have h2 : 2 * R ≤ 2 * (1 / r) := by linarith
    calc R + 1 ≤ 2 * (1 / r) := this.trans h2
      _ = 2 / r := by ring
  have h2r : 1 ≤ 2 / r := by linarith
  have hΛ1 : 1 ≤ Λr r := by
    simp only [hΛr]
    have h1 : 1 ≤ Cf ^ 4 := one_le_pow₀ hCf1
    have h2 : 1 ≤ (2 / r) ^ 6 := one_le_pow₀ h2r
    nlinarith
  have hpmcd : ContDiff ℝ 3 pm := (hpw.of_le (by simp)).comp (L.contDiff.add contDiff_const)
  set δ : ℝ := μ / (2 * Λr r) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := by
    rw [hδ, div_le_iff₀ (by positivity)]; nlinarith
  have hΛδ : Λr r * δ ≤ μ / 2 := by
    rw [hδ]; field_simp; exact le_refl _
  have hpmj : ∀ i, 1 ≤ i → i ≤ 3 → ∀ q' ∈ ball p δ, ‖iteratedFDeriv ℝ i pm q'‖ ≤ Λr r := by
    intro i hi1 hi3 q' hq'
    have hw : ‖wProj (L q' + c)‖ < 1 := by
      rw [hwL]
      have h1 := norm_wProj_le q'
      have h2 : ‖q'‖ < 1 / 4 + δ := by
        have := norm_sub_norm_le q' p
        rw [mem_ball, dist_eq_norm] at hq'
        rw [mem_ball_zero_iff] at hp
        linarith
      linarith
    have h1 := crA_iter_affine (n := 3) (hpw.of_le (by simp)) L c q' hi3
    have h2 := hpwj i hi1 hi3 (L q' + c) hw
    have hL1 : ‖L‖ ≤ Cf * (2 / r) ^ 2 := by
      refine hLn.trans ?_
      gcongr
    have hCr1 : 1 ≤ Cf * (2 / r) ^ 2 := by
      have := one_le_pow₀ (n := 2) h2r; nlinarith
    calc ‖iteratedFDeriv ℝ i pm q'‖ ≤ ‖iteratedFDeriv ℝ i pw (L q' + c)‖ * ‖L‖ ^ i := h1
      _ ≤ Cf * (Cf * (2 / r) ^ 2) ^ i := by gcongr
      _ ≤ Cf * (Cf * (2 / r) ^ 2) ^ 3 := by
          gcongr
      _ = Λr r := by simp only [hΛr]; ring
  obtain ⟨τ, hτ0, hτc, hτm, hτj⟩ := htr (Sf.datum hI k) z ((G.atlas k).chart z) raw Φe pm p se μ (Λr r) δ
    hrawc hse0 hμ0 (by linarith) (by rw [hseρ]; exact hθμ) hΦp
    (hΦsm.contMDiffOn.mono (fun _ _ => Set.mem_univ _))
    (hΦcd.mono hballμ)
    (fun j hj v hv => by
      have h1 := hΦj j hj v (hballμ hv)
      have h2 : μ ^ j ≤ 1 := pow_le_one₀ hμ0.le hμ1
      calc _ ≤ ‖iteratedFDeriv ℝ j (fun q => se⁻¹ ^ 3 • chartReading Φe (Sf.datum hI k).φ q) v‖ * 1 := by
            gcongr
        _ ≤ B := by rw [mul_one]; exact h1)
    (fun v hv => hΦpos v (hballμ hv)) hpmcd hΛ1 hδ0 hΛδ hpmj
  refine ⟨τ, hτ0, fun q' hq' => ?_, ?_, hτc.of_le (by norm_num)⟩
  · obtain ⟨h1, h2, h3⟩ := hτm q' hq'
    have hc0 : 0 < G.c₀ := hc₀.1
    have hn : ‖τ q'‖ ≤ G.c₀ := by rw [mem_ball_zero_iff] at h1; linarith
    have hpmq : ‖pm q'‖ ≤ 1 := by
      rw [hpm0, mem_ball_zero_iff] at h3; linarith
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff] at h1 ⊢; linarith
    · rw [hrawc.eq, acpt_sqBall_eq hc₀.1 hn, h2, ← hΦeq q' hpmq]
  · have hBj0 : 0 ≤ Bj r := by simp only [hBj, hΛr]; positivity
    have hj' : ∀ j ≤ 3, ∀ x ∈ ball p δ, ‖iteratedFDeriv ℝ j τ x‖ ≤ Bj r := by
      intro j hj x hx
      have := hτj j hj x hx
      rwa [hseρ] at this
    exact atg_holder2_of_jets alpha0_le_one (hδ1.trans (by norm_num)) hBj0 hτc hj'

end CrudeA4
end Approx
end EinsteinSmallDiameter
