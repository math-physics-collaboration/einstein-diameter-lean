import EinsteinSmallDiameter.Approx.AtlasModelsCoreAtlasAux1
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingAux1
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingCrudeAuxW1a
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingCrudeAuxW2a

/-!
# AtlasModelsCoreReadingCrudeAux1: generic analysis for the crude chart

No project geometry here. Contents:
* `crA_transition_of_factor` — the DEGENERATE transition: if a (degenerate) chart `Φ` factors as `Φe ∘ pm` near `p`
  with `Φe` a non-degenerate model chart (hypotheses of `transition_of_modelChart` at `pm p`) and `pm` `C³` with
  `‖D^iπ‖ ≤ Λ` (`1 ≤ i ≤ 3`), then `τ = τe ∘ pm` lifts `Φ` through the raw chart on `B(p, δ)` (`Λδ ≤ μ/2`) with
  `‖D^jτ‖ ≤ 6·Bτ·Λ³`, `Bτ = C(s_e/ρ(z))/(μ/2)²`;
* `crA_iter_transfer'`, `crA_transfer_holder'` — the transfer lemmas of the honest reading with an operator-norm bound
  `‖pullCLM B‖ ≤ b` instead of `‖B‖ᵏ` (the crude count NEEDS this: `‖B‖³ = (1+e)³` makes the error `R⁷ε log`, which is
  NOT `≤ C ε^{1/4}`; with `b = 1 + 3e` it is `R⁵ ε log`) and with a LOCAL representation
  (`=ᶠ[𝓝 p]`), since the crude factorisation holds only near each point;
* further lemmas: `crA_pullAlt_rankOne` (pull-back by `D + rank one`), `crA_pull_jets` (jets of
  `u ↦ pullAlt (Dπ u) (G (pm u))`), `crA_final_arith` (exponent count).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
namespace CrudeA1

open Construction Existence Nil CoreReadingA1

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- **Generic degenerate transition.** See the header. -/
theorem crA_transition_of_factor (c₀ A B : ℝ) (hc : 0 < c₀) (hc1 : c₀ < 1) (hA : 0 < A) (hB : 0 < B) :
    ∃ κ₀ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : G2Datum) (z : D.M) (Φz raw Φe : E7 → D.M) (pm : E7 → E7) (p : E7)
      (se μ Λ δ : ℝ),
      RawChart D c₀ A z Φz raw → 0 < se → 0 < μ → μ ≤ 2 → se / D.ρ z * μ ≤ κ₀ → Φe (pm p) = z →
      ContMDiffOn 𝓘₇ 𝓘₇ ∞ Φe (ball (pm p) μ) →
      ContDiffOn ℝ 3 (fun q => se⁻¹ ^ 3 • chartReading Φe D.φ q) (ball (pm p) μ) →
      (∀ j ≤ 3, ∀ q ∈ ball (pm p) μ, ‖iteratedFDeriv ℝ j (fun q => se⁻¹ ^ 3 • chartReading Φe D.φ q) q‖ * μ ^ j ≤ B) →
      (∀ q ∈ ball (pm p) μ, IsPositive (se⁻¹ ^ 3 • chartReading Φe D.φ q) ∧
        ∀ w : E7, B⁻¹ * ‖w‖ ^ 2 ≤ ‖frame (se⁻¹ ^ 3 • chartReading Φe D.φ q) w‖ ^ 2) →
      ContDiff ℝ 3 pm → 1 ≤ Λ → 0 < δ → Λ * δ ≤ μ / 2 →
      (∀ i, 1 ≤ i → i ≤ 3 → ∀ q ∈ ball p δ, ‖iteratedFDeriv ℝ i pm q‖ ≤ Λ) →
      ∃ τ : E7 → E7, τ p = 0 ∧ ContDiffOn ℝ 3 τ (ball p δ) ∧
        (∀ q ∈ ball p δ, τ q ∈ ball (0 : E7) (c₀ / 2) ∧ raw (τ q) = Φe (pm q) ∧ pm q ∈ ball (pm p) (μ / 2)) ∧
        ∀ j ≤ 3, ∀ q ∈ ball p δ, ‖iteratedFDeriv ℝ j τ q‖ ≤ 6 * (C * (se / D.ρ z) / (μ / 2) ^ 2) * Λ ^ 3 := by
  obtain ⟨κ₀, hκ₀, C, hC⟩ := transition_of_modelChart c₀ A B hc hc1 hA hB
  refine ⟨κ₀, hκ₀, max C 0, le_max_right _ _, ?_⟩
  intro D z Φz raw Φe pm p se μ Λ δ hraw hse hμ hμ2 hsm hΦp hΦe hcd hjet hpl hπ hΛ hδ hΛδ hπj
  obtain ⟨τe, hτ0, hτs, hτm, hτj⟩ := hC D z Φz raw Φe (pm p) se μ hraw hse hμ hsm hΦp hΦe hcd hjet hpl
  have hρz : 0 < D.ρ z := csAux_rho_pos D z
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  -- `pm` maps `B(p, δ)` into `B(pm p, μ/2)` (mean value inequality)
  have hdiffπ : ∀ x ∈ ball p δ, DifferentiableAt ℝ pm x := fun x _ => (hπ.differentiable (by norm_num)) x
  have hDπ : ∀ x ∈ ball p δ, ‖fderiv ℝ pm x‖ ≤ Λ := by
    intro x hx
    have h := hπj 1 le_rfl (by norm_num) x hx
    rwa [norm_iteratedFDeriv_one] at h
  have hmaps : MapsTo pm (ball p δ) (ball (pm p) (μ / 2)) := by
    intro q hq
    have h1 := (convex_ball p δ).norm_image_sub_le_of_norm_fderiv_le hdiffπ hDπ (mem_ball_self hδ) hq
    rw [mem_ball, dist_eq_norm]
    have hq' : ‖q - p‖ < δ := by rw [← dist_eq_norm]; exact hq
    calc ‖pm q - pm p‖ ≤ Λ * ‖q - p‖ := h1
      _ < Λ * δ := by gcongr
      _ ≤ μ / 2 := hΛδ
  set τ : E7 → E7 := fun q => τe (pm q) with hτ
  have hτc : ContDiffOn ℝ 3 τ (ball p δ) :=
    (hτs.of_le (by simp)).comp hπ.contDiffOn hmaps
  refine ⟨τ, hτ0, hτc, fun q hq => ⟨(hτm (pm q) (hmaps hq)).1, (hτm (pm q) (hmaps hq)).2, hmaps hq⟩, ?_⟩
  -- jets
  set ℓ : ℝ := se / D.ρ z with hℓ
  have hℓ0 : 0 ≤ ℓ := by positivity
  set C' : ℝ := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  set m : ℝ := μ / 2 with hm
  have hm0 : 0 < m := by positivity
  have hm1 : m ≤ 1 := by rw [hm]; linarith
  set Bτ : ℝ := C' * ℓ / m ^ 2 with hBτ
  have hBτ0 : 0 ≤ Bτ := by positivity
  have hjB : ∀ i ≤ 3, ∀ x ∈ ball (pm p) m, ‖iteratedFDeriv ℝ i τe x‖ ≤ Bτ := by
    intro i hi x hx
    have h1 := hτj i hi x hx
    have hpi : 0 < m ^ i := by positivity
    have h2 : ‖iteratedFDeriv ℝ i τe x‖ ≤ C' * ℓ * m / m ^ i := by
      rw [le_div_iff₀ hpi]
      refine h1.trans ?_
      have : C * ℓ * m ≤ C' * ℓ * m := by gcongr; exact le_max_left _ _
      exact this
    refine h2.trans ?_
    have hpw : m ^ 3 ≤ m ^ i := pow_le_pow_of_le_one hm0.le hm1 hi
    calc C' * ℓ * m / m ^ i ≤ C' * ℓ * m / m ^ 3 := by gcongr
      _ = Bτ := by rw [hBτ]; field_simp
  have hdiff : ContDiffOn ℝ 3 τe (ball (pm p) m) := hτs.of_le (by simp)
  intro j hj x hx
  have hmain := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := τe) (f := pm)
    (n := j) (s := ball p δ) (t := ball (pm p) m) (x := x) (N := 3) (C := Bτ) (D := Λ)
    hdiff hπ.contDiffOn (by exact_mod_cast hj) isOpen_ball.uniqueDiffOn isOpen_ball.uniqueDiffOn
    hmaps hx
    (fun i hi => by
      rw [iteratedFDerivWithin_of_isOpen i isOpen_ball (hmaps hx)]
      exact hjB i (hi.trans hj) _ (hmaps hx))
    (fun i h1 hi => by
      rw [iteratedFDerivWithin_of_isOpen i isOpen_ball hx]
      exact (hπj i h1 (hi.trans hj) x hx).trans (le_self_pow₀ hΛ (by omega)))
  rw [iteratedFDerivWithin_of_isOpen j isOpen_ball hx] at hmain
  have hfac : ((j.factorial : ℕ) : ℝ) ≤ 6 := by
    interval_cases j <;> norm_num [Nat.factorial]
  have hpw : Λ ^ j ≤ Λ ^ 3 := pow_le_pow_right₀ hΛ hj
  calc ‖iteratedFDeriv ℝ j (τe ∘ pm) x‖ ≤ ((j.factorial : ℕ) : ℝ) * Bτ * Λ ^ j := hmain
    _ ≤ 6 * Bτ * Λ ^ 3 := by gcongr

/-- **Jets of a transferred reading, operator-norm form (copy of `coRA_iter_transfer`).** -/
theorem crA_iter_transfer' {k : ℕ} {G : E7 → Alt k} {n : ℕ} (hG : ContDiff ℝ n G) (B L : E7 →L[ℝ] E7) (c p : E7)
    {j : ℕ} (hj : j ≤ n) {b : ℝ} (hb : ‖(pullCLM B : Alt k →L[ℝ] Alt k)‖ ≤ b) :
    ‖iteratedFDeriv ℝ j (fun p' => pullAlt B (G (L p' + c))) p‖ ≤
      b * (‖L‖ ^ j * ‖iteratedFDeriv ℝ j G (L p + c)‖) := by
  set G' : E7 → Alt k := fun q => G (q + c) with hG'
  have hG'c : ContDiff ℝ n G' := hG.comp (contDiff_id.add contDiff_const)
  have hGL : ContDiff ℝ n (G' ∘ L) := hG'c.comp L.contDiff
  have e : (fun p' => pullAlt B (G (L p' + c))) = (pullCLM B : Alt k →L[ℝ] Alt k) ∘ (G' ∘ L) := by
    funext p'; rfl
  rw [e]
  have h1 := (pullCLM B : Alt k →L[ℝ] Alt k).norm_iteratedFDeriv_comp_left (x := p) hGL.contDiffAt
    (n := j) (by exact_mod_cast hj)
  have h2 : iteratedFDeriv ℝ j (G' ∘ L) p = (iteratedFDeriv ℝ j G' (L p)).compContinuousLinearMap fun _ => L :=
    L.iteratedFDeriv_comp_right hG'c p (by exact_mod_cast hj)
  have h3 : ‖iteratedFDeriv ℝ j (G' ∘ L) p‖ ≤ ‖iteratedFDeriv ℝ j G' (L p)‖ * ‖L‖ ^ j := by
    rw [h2]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp
  have h4 : iteratedFDeriv ℝ j G' (L p) = iteratedFDeriv ℝ j G (L p + c) :=
    iteratedFDeriv_comp_add_right j c (L p)
  rw [h4] at h3
  calc _ ≤ ‖(pullCLM B : Alt k →L[ℝ] Alt k)‖ * ‖iteratedFDeriv ℝ j (G' ∘ L) p‖ := h1
    _ ≤ b * (‖iteratedFDeriv ℝ j G (L p + c)‖ * ‖L‖ ^ j) := by
        have hb0 : 0 ≤ b := le_trans (norm_nonneg (pullCLM B : Alt k →L[ℝ] Alt k)) hb
        gcongr
    _ = _ := by ring

/-- **Local transfer of `C²` jets and `C^{1,α}` on `B(0, 1/2)`.** As `coRA_transfer_holder`, but the
representation `F = pullAlt B ∘ G ∘ (L · + c)` is only required NEAR each point and the pull-back is bounded in operator
norm by `b`. -/
theorem crA_transfer_holder' {k : ℕ} {α : ℝ≥0} (hα : α ≤ 1) {F : E7 → Alt k} (hF : ContDiff ℝ 2 F)
    {b Λ E : ℝ} (hb : 0 ≤ b) (hΛ : 0 ≤ Λ)
    (hrep : ∀ p ∈ ball (0 : E7) (1 / 2), ∃ (B L : E7 →L[ℝ] E7) (c : E7) (G : E7 → Alt k),
      ContDiff ℝ 2 G ∧ ‖(pullCLM B : Alt k →L[ℝ] Alt k)‖ ≤ b ∧ ‖L‖ ≤ Λ ∧
      F =ᶠ[𝓝 p] (fun p' => pullAlt B (G (L p' + c))) ∧
      ∀ j ≤ 2, ‖iteratedFDeriv ℝ j G (L p + c)‖ ≤ E) :
    holderENormOn 1 α (ball 0 (1 / 2)) F ≤ ENNReal.ofReal (b * (1 + Λ + 2 * Λ ^ 2) * E) := by
  have key : ∀ p ∈ ball (0 : E7) (1 / 2), ∀ j ≤ 2, ‖iteratedFDeriv ℝ j F p‖ ≤ b * (Λ ^ j * E) := by
    intro p hp j hj
    obtain ⟨B, L, c, G, hG, hB, hL, hFe, hjet⟩ := hrep p hp
    have h := crA_iter_transfer' (n := 2) hG B L c p hj hB
    rw [← (hFe.iteratedFDeriv ℝ j).eq_of_nhds] at h
    refine h.trans ?_
    gcongr
    exact hjet j hj
  have h0 : ∀ p ∈ ball (0 : E7) (1 / 2), ‖F p‖ ≤ b * (Λ ^ 0 * E) := by
    intro p hp
    have := key p hp 0 (by norm_num)
    rwa [norm_iteratedFDeriv_zero] at this
  refine (coRA_holder_of_C2 hα hF h0 (fun p hp => key p hp 1 (by norm_num))
    (fun p hp => key p hp 2 (by norm_num))).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  ring

/-- **CA1a. Pull-back of a 3-form by `D + (rank one)`.** For `‖D‖ ≤ 1` and the rank-one map
`N = a.smulRight n` (`v ↦ a(v) n`): `‖pullAlt (D + N) ω‖ ≤ (1 + 3‖a‖‖n‖)‖ω‖`.
Plan: evaluate on `v₁, v₂, v₃` (`ContinuousAlternatingMap.opNorm_le_bound`); multilinear expansion of
`ω(Dv₁ + a(v₁)n, Dv₂ + a(v₂)n, Dv₃ + a(v₃)n)` (`map_add` in each slot, `map_smul`): the term `ω(Dv)` is `≤ ‖ω‖Π‖vᵢ‖`, the three
terms with ONE `n` are `≤ ‖ω‖‖a‖‖n‖Π‖vᵢ‖` each, the four terms with two or three `n`'s vanish
(`ContinuousAlternatingMap.map_eq_zero_of_eq`: two equal arguments `n`). Test: `D = id`, `N = e·(dx¹ ⊗ e₃)` on `ω = dx¹²³` gives
`ω` exactly; on `ω = dx²³⁴`… the bound `1 + 3e` is attained up to the factor `3` only. TRUE (algebra). -/
theorem crA_pullAlt_rankOne (D : E7 →L[ℝ] E7) (hD : ‖D‖ ≤ 1) (a : E7 →L[ℝ] ℝ) (n : E7) (om : Alt 3) :
    ‖pullAlt (D + a.smulRight n) om‖ ≤ (1 + 3 * (‖a‖ * ‖n‖)) * ‖om‖ := by
  exact CrudeW1.crW1_pullAlt_rankOne D hD a n om

/-- **CA1b. Jets of a pull-back through a nonlinear map.** For `G : ℝ⁷ → Altᵏ` of class `C²` and
`pm : ℝ⁷ → ℝ⁷` of class `C³`, with `‖D^iG(pm u)‖ ≤ E` (`i ≤ 2`) and `‖D^iπ(u)‖ ≤ Cπ` (`1 ≤ i ≤ 3`):
`‖D^j (u' ↦ pullAlt (Dπ u') (G (pm u'))) u‖ ≤ (k + 3)² (1 + Cπ)^{k+2} E` for `j ≤ 2`.
Plan: `pullAlt B ω = M (ω, B, …, B)` with `M` the `(k+1)`-multilinear map `(ω, B₁, …, B_k) ↦ ω ∘ (B₁, …, B_k)` of norm `≤ 1`
(or: `pullCLM` composed with the `k`-fold power); write the function as `M ∘ (G ∘ pm, fderiv pm, …, fderiv pm)` and use the
Leibniz rule for multilinear maps (`ContinuousMultilinearMap.norm_iteratedFDeriv_le`-type bounds, or do `j = 1, 2` by hand
with `fderiv` of `compContinuousLinearMap`); `D(G∘pm) = DG·Dπ`, `D²(G∘pm) = D²G(Dπ,Dπ) + DG·D²pm` (`norm_iteratedFDeriv_comp_le`),
`D(fderiv pm) = D²pm`, `D²(fderiv pm) = D³pm`. Count: at most `(k+1)²` terms, each `≤ E(1 + Cπ)^{k+2}`. TRUE (`k = 0`: `D²(G∘pm) ≤
E(Cπ² + Cπ)`). -/
theorem crA_pull_jets {k : ℕ} {G : E7 → Alt k} {pm : E7 → E7} (hG : ContDiff ℝ 2 G) (hπ : ContDiff ℝ 3 pm) (u : E7)
    {E Cπ : ℝ} (hE : ∀ i ≤ 2, ‖iteratedFDeriv ℝ i G (pm u)‖ ≤ E)
    (hC : ∀ i, 1 ≤ i → i ≤ 3 → ‖iteratedFDeriv ℝ i pm u‖ ≤ Cπ) :
    ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (fun u' => pullAlt (fderiv ℝ pm u') (G (pm u'))) u‖ ≤
      ((k : ℝ) + 3) ^ 2 * (1 + Cπ) ^ (k + 2) * E := by
  exact fun j hj => (CrudeW2.pull_jets hG hπ u hE hC).2 j hj

/-- **CA1c. Exponent count of the crude reading** :
for `0 < ε ≤ 1` and `1 ≤ R ≤ ε^{-1/8}`: `(R + 1)⁵ ε log(1/ε) ≤ 256 ε^{1/4}`.
Plan: `(R+1)⁵ ≤ 32R⁵ ≤ 32 ε^{-5/8}` (`Real.rpow_natCast`, `Real.rpow_le_rpow`), so the left side is `≤ 32 ε^{1/4}·ε^{1/8}log(1/ε)`,
and `x^{1/8} log(1/x) ≤ 8` on `(0,1]` (`Real.log_le_sub_one_of_pos` applied to `x^{-1/8}`: `log(1/x) = 8 log(x^{-1/8}) ≤
8x^{-1/8}`), so the left side is `≤ 32·8 ε^{1/4}`. (Compare `CoreReadingA6.coRA_final_arith`, same technique for `R²`.) TRUE. -/
theorem crA_final_arith {ε R : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hR1 : 1 ≤ R) (hRX : R ≤ ε⁻¹ ^ (1 / 8 : ℝ)) :
    (R + 1) ^ 5 * (ε * Real.log (1 / ε)) ≤ 256 * ε ^ (1 / 4 : ℝ) := by
  exact CrudeW1.crW1_final_arith hε0 hε1 hR1 hRX

end CrudeA1
end Approx
end EinsteinSmallDiameter
