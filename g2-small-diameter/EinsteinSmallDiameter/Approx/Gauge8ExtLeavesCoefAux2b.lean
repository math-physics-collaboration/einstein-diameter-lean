import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesCoefAux2a
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesCoefAux2a_Faa
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesCoefAux2b_Red

/-!
# JC2b / JC2c: interface statements

* **JC2b `phiAB_jets`**: the explicit function `Φ = PhiAB` of `Gauge8ExtLeavesCoefAux2a_Loc.lean` (frame component of `G_σ`
  in the array coordinates `X ∈ ℝ³`) is smooth off the charges and has `‖D^kΦ(X)‖ ≤ C m̃ L_T^{−k}` (`k ≤ 5`) at every `X`
  at distance `≥ 3L_T/16` from the charges `2cL_T e_z`; `C` uniform in `P` (`L₂ = L₃`, `g_s` relation), `mn0`, `a, b`.
* **JC2c `otherC_jets_assembly`**: the statement of `otherCoef_jets` (`Gauge8ExtLeavesCoef.lean`; `otherC = otherCoef` by `rfl`, a copy because that file would otherwise import itself), proved from
  `otherCoef_local` (JC2a), `thetaHat_jets` (JC2a, JO1), `phiAB_jets` (JC2b) and Faà di Bruno
  (`norm_iteratedFDerivWithin_comp_le`, after rescaling by `L_T`).

Scaling test (by hand): in `Φ = Rform − ⋆_⊥dσloc`, with `δ = L_T/L₂ ≤ 1/4`, `ε = (5/2π)δ²`,
`m̃ = L_T/(2L₂²)`, `ε/L_T = 5m̃/π`:
* `2m̃·Hb(x(X))`: `D^k_X` costs `(2L₂)^{−k} ≤ L_T^{−k}`, `|Hb| ≤ Cε(1 + log(L₂/L_T))`, and `ε log(1/δ) ≤ C`, so `≤ C m̃ L_T^{−k}`;
* `dσ_k = ∂_k(Hb∘x) + ∂_kTarr`: `Hb`-part `≤ Cε log(1/δ)/L₂ ≤ C m̃ (δ log(1/δ))`; `Tarr`-part `≤ Cε/L_T = Cm̃` near the charges
  (distance `≥ 3L_T/16`: `D^j arrayPot` bounded for `j ≥ 1` on the unit scale, `P1` atoms `cfb_array_unit6`, `cfb_array_far`), and
  `χ'`-terms `≤ Cε(1 + log(L₂/L_T))/L₂`;
* `blkMain`: `2m̃χ·∂𝔥·X_i`, `∂𝔥 ~ (ε/L_T)·∂arrayPot`, `|X_i| ≲ ρ_X`: `≤ C m̃ ε L_T^{−k}`;
* `blkTail`: supported in `L₂/4 ≤ ρ_X ≤ L₂/2`: `hCh`, `aInt` decay like `e^{−πρ/L_T}`, and `bbX·χ'·X_i ~ m̃ε(1 + log(L₂/L_T))`,
  derivatives at scale `L₂`.
Order 0 matches the proved `far_term_bound`.
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace GaugeExtX
namespace CoefAux2b

open Construction Construction.PrequantumCert Nil EndDefs Curv Curv.CM Curv.CD Curv.CS
open EinsteinSmallDiameter.Approx.BulkTorsion
open CoefAux2a

/-- **JC2b.** Uniform order-5 jets of the array-coordinate function `PhiAB` away from the charges.
Proved from three atoms of `Gauge8ExtLeavesCoefAux2b_Red.lean`: `tarr_jets`, `blkMain_jets`, `blkTail_jets`
(the `Hb` part `Hbx_jets` is proved in `Gauge8ExtLeavesCoefAux2b_Hb.lean`). Plan for the atoms: `GoodAtN m` bound algebra
(`norm_iteratedFDeriv_mul_le`), `chiXf`, `chiG`, `hArr`, `gArr`, `Aarr`, `bbX`, `hCh`, `aInt` (via `Ipr`, `BetaBound10`), from
the order-6 unit atoms of `PotAux1`. -/
theorem phiAB_jets : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (mn0 : ℤ × ℤ) (a b : Fin 6) (X : E3p),
    (∀ c : ℤ, 3 * P.LT / 16 ≤ ‖X - ((2 * c : ℝ) * P.LT) • Assembly.Potentials.ez‖) →
    ContDiffAt ℝ ∞ (PhiAB P mn0 a b) X ∧
    ∀ k ≤ 5, ‖iteratedFDeriv ℝ k (PhiAB P mn0 a b) X‖ ≤ C * Scales.mt P * P.LT ^ (-(k : ℤ)) :=
  phiAB_jets_aux

/-- **JC2c.** The statement of `GaugeExtX.otherCoef_jets`, from JC2a, JO1 and JC2b. -/
theorem otherC_jets_assembly : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (Fm F : Fam), F ≠ Fm → ∀ (n₀ : E3) (i j : Fin 6),
    ContDiffOn ℝ ∞ (fun ξ ↦ otherC P F i j (psiHat P Fm n₀ ξ)) {ξ : NX | ‖ξ.2‖ < 3 * P.LT / 8} ∧
    ∀ k ≤ 5, ∀ ξ : NX, ‖ξ.1‖ ≤ P.LT → ‖ξ.2‖ ≤ 9 * P.LT / 32 →
      ‖iteratedFDeriv ℝ k (fun ξ ↦ otherC P F i j (psiHat P Fm n₀ ξ)) ξ‖ ≤
        C * Scales.mt P * P.LT ^ (-(k : ℤ)) := by
  obtain ⟨CΘ, hCΘ0, hΘ⟩ := thetaHat_jets
  obtain ⟨CΦ, hCΦ0, hΦ⟩ := phiAB_jets
  set K : ℝ := max CΘ 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  refine ⟨120 * CΦ * K ^ 5, by positivity, fun P h23 hgs Fm F hF n₀ i j => ?_⟩
  have hLT := P.LT_pos
  have hmt := mt_pos P
  -- pointwise facts
  have hdist : ∀ (mn0 : ℤ × ℤ) (ξ : NX), ‖ξ.2‖ < 3 * P.LT / 8 → ∀ (X : E3p),
      ‖X - thetaHat P Fm F mn0 n₀ ξ‖ < 3 * P.LT / 16 →
      ∀ c : ℤ, 3 * P.LT / 16 ≤ ‖X - ((2 * c : ℝ) * P.LT) • Assembly.Potentials.ez‖ := by
    intro mn0 ξ hξ X hX c
    have h1 := thetaHat_charge_dist P Fm F hF mn0 n₀ ξ hξ c
    have h2 : ‖thetaHat P Fm F mn0 n₀ ξ - ((2 * c : ℝ) * P.LT) • Assembly.Potentials.ez‖ ≤
        ‖thetaHat P Fm F mn0 n₀ ξ - X‖ + ‖X - ((2 * c : ℝ) * P.LT) • Assembly.Potentials.ez‖ := by
      have := norm_add_le (thetaHat P Fm F mn0 n₀ ξ - X) (X - ((2 * c : ℝ) * P.LT) • Assembly.Potentials.ez)
      simpa using this
    have h3 : ‖thetaHat P Fm F mn0 n₀ ξ - X‖ = ‖X - thetaHat P Fm F mn0 n₀ ξ‖ := norm_sub_rev _ _
    linarith
  have hdist0 : ∀ (mn0 : ℤ × ℤ) (ξ : NX), ‖ξ.2‖ < 3 * P.LT / 8 →
      ∀ c : ℤ, 3 * P.LT / 16 ≤ ‖thetaHat P Fm F mn0 n₀ ξ - ((2 * c : ℝ) * P.LT) • Assembly.Potentials.ez‖ :=
    fun mn0 ξ hξ => hdist mn0 ξ hξ _ (by rw [sub_self, norm_zero]; positivity)
  have hsmooth : ∀ (mn0 : ℤ × ℤ) (ξ : NX), ‖ξ.2‖ < 3 * P.LT / 8 →
      ContDiffAt ℝ ∞ (fun ξ' ↦ PhiAB P mn0 (psiPerm F i) (psiPerm F j) (thetaHat P Fm F mn0 n₀ ξ')) ξ := by
    intro mn0 ξ hξ
    have h := (hΦ P h23 hgs mn0 (psiPerm F i) (psiPerm F j) (thetaHat P Fm F mn0 n₀ ξ)
      (hdist0 mn0 ξ hξ)).1
    exact ContDiffAt.comp (g := PhiAB P mn0 (psiPerm F i) (psiPerm F j)) (f := thetaHat P Fm F mn0 n₀) ξ h
      (contDiff_thetaHat P Fm F mn0 n₀).contDiffAt
  refine ⟨?_, ?_⟩
  · intro ξ hξ
    obtain ⟨mn0, -, hev⟩ := otherCoef_local P h23 Fm F hF n₀ i j ξ hξ
    refine ContDiffAt.contDiffWithinAt ?_
    have h1 : ContDiffAt ℝ ∞ (fun ξ' ↦ psiSign F i * psiSign F j *
        PhiAB P mn0 (psiPerm F i) (psiPerm F j) (thetaHat P Fm F mn0 n₀ ξ')) ξ :=
      contDiffAt_const.mul (hsmooth mn0 ξ hξ)
    exact h1.congr_of_eventuallyEq (hev.mono fun ξ' h => h.2.2)
  · intro k hk ξ hξ1 hξ2
    have hξ2' : ‖ξ.2‖ < 3 * P.LT / 8 := by linarith
    obtain ⟨mn0, hmn0, hev⟩ := otherCoef_local P h23 Fm F hF n₀ i j ξ hξ2'
    set Φ : E3p → ℝ := PhiAB P mn0 (psiPerm F i) (psiPerm F j) with hΦdef
    set Θ := thetaHat P Fm F mn0 n₀ with hΘdef
    set a : ℝ := psiSign F i * psiSign F j with ha
    have ha1 : |a| ≤ 1 := by
      rw [ha, abs_mul, abs_psiSign, abs_psiSign]; norm_num
    -- function equality near `ξ`
    have hfeq : iteratedFDeriv ℝ k (fun ξ' ↦ otherC P F i j (psiHat P Fm n₀ ξ')) ξ =
        iteratedFDeriv ℝ k (fun ξ' ↦ a • (Φ (Θ ξ'))) ξ := by
      have h1 : (fun ξ' ↦ otherC P F i j (psiHat P Fm n₀ ξ')) =ᶠ[nhds ξ] fun ξ' ↦ a • (Φ (Θ ξ')) :=
        hev.mono fun ξ' h => by simpa [ha, hΦdef, hΘdef, mul_assoc] using h.2.2
      have h1' : (fun ξ' ↦ otherC P F i j (psiHat P Fm n₀ ξ')) =ᶠ[nhdsWithin ξ Set.univ]
          fun ξ' ↦ a • (Φ (Θ ξ')) := by rwa [nhdsWithin_univ]
      have := Filter.EventuallyEq.iteratedFDerivWithin_eq (𝕜 := ℝ) h1' (by simpa using h1.eq_of_nhds) k
      simpa [iteratedFDerivWithin_univ] using this
    rw [hfeq]
    have hΦΘ : ContDiffAt ℝ ∞ (fun ξ' ↦ Φ (Θ ξ')) ξ := hsmooth mn0 ξ hξ2'
    have hk' : ContDiffAt ℝ (k : WithTop ℕ∞) (fun ξ' ↦ Φ (Θ ξ')) ξ := hΦΘ.of_le (by exact_mod_cast le_top)
    rw [iteratedFDeriv_const_smul_apply' hk', norm_smul, Real.norm_eq_abs]
    -- Faà di Bruno
    have hξΘ : ξ ∈ thetaRegion P Fm F mn0 n₀ := ⟨by linarith, hξ2', by linarith⟩
    set t : Set E3p := Metric.ball (Θ ξ) (3 * P.LT / 16) with ht
    set s : Set NX := thetaRegion P Fm F mn0 n₀ ∩ {ξ' | ‖ξ'.2‖ < 3 * P.LT / 8} ∩ (Θ ⁻¹' t) with hs
    have hso : IsOpen s :=
      ((isOpen_thetaRegion P Fm F mn0 n₀).inter (isOpen_lt continuous_snd.norm continuous_const)).inter
        (Metric.isOpen_ball.preimage (contDiff_thetaHat P Fm F mn0 n₀).continuous)
    have hξs : ξ ∈ s := ⟨⟨hξΘ, hξ2'⟩, by simp [ht, Metric.mem_ball]; positivity⟩
    have hΦt : ContDiffOn ℝ k Φ t := by
      intro X hX
      have hX' := hdist mn0 ξ hξ2' X (by simpa [ht, Metric.mem_ball, dist_eq_norm] using hX)
      exact ((hΦ P h23 hgs mn0 (psiPerm F i) (psiPerm F j) X hX').1.of_le
        (by exact_mod_cast le_top)).contDiffWithinAt
    have hΘs : ContDiffOn ℝ k Θ s :=
      (contDiff_thetaHat P Fm F mn0 n₀).contDiffOn.of_le (by exact_mod_cast le_top)
    have hmaps : Set.MapsTo Θ s t := fun ξ' hξ' => hξ'.2
    have hC : ∀ i' ≤ k, ‖iteratedFDeriv ℝ i' Φ (Θ ξ)‖ ≤ (CΦ * Scales.mt P) * P.LT ^ (-(i' : ℤ)) := fun i' hi' =>
      (hΦ P h23 hgs mn0 (psiPerm F i) (psiPerm F j) (Θ ξ) (hdist0 mn0 ξ hξ2')).2 i' (by omega)
    have hD : ∀ i', 1 ≤ i' → i' ≤ k → ‖iteratedFDeriv ℝ i' Θ ξ‖ ≤ K * P.LT ^ (1 - (i' : ℤ)) := by
      intro i' h1 h2
      refine (hΘ P h23 Fm F mn0 n₀ i' h1 (by omega) ξ hξΘ).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (zpow_nonneg hLT.le _)
    have key := comp_scaled_bound k P.LT (CΦ * Scales.mt P) K hLT hK1 Φ Θ s t ξ hso Metric.isOpen_ball hΦt hΘs
      hmaps hξs hC hD
    refine (mul_le_mul ha1 key (norm_nonneg _) zero_le_one).trans ?_
    have hf : (k.factorial : ℝ) ≤ 120 := by
      have : k.factorial ≤ (5 : ℕ).factorial := Nat.factorial_le hk
      exact_mod_cast this
    have hKk : K ^ k ≤ K ^ 5 := pow_le_pow_right₀ hK1 hk
    have hz : 0 ≤ P.LT ^ (-(k : ℤ)) := zpow_nonneg hLT.le _
    have hn : 0 ≤ CΦ * Scales.mt P := by positivity
    calc 1 * (↑k.factorial * (CΦ * Scales.mt P) * K ^ k * P.LT ^ (-(k : ℤ)))
        ≤ 120 * (CΦ * Scales.mt P) * K ^ 5 * P.LT ^ (-(k : ℤ)) := by
          rw [one_mul]
          refine mul_le_mul_of_nonneg_right ?_ hz
          have h1 : (k.factorial : ℝ) * (CΦ * Scales.mt P) ≤ 120 * (CΦ * Scales.mt P) :=
            mul_le_mul_of_nonneg_right hf hn
          calc (k.factorial : ℝ) * (CΦ * Scales.mt P) * K ^ k ≤ 120 * (CΦ * Scales.mt P) * K ^ k :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ ≤ 120 * (CΦ * Scales.mt P) * K ^ 5 := mul_le_mul_of_nonneg_left hKk (by positivity)
      _ = 120 * CΦ * K ^ 5 * Scales.mt P * P.LT ^ (-(k : ℤ)) := by ring

end CoefAux2b
end GaugeExtX
end Approx
end EinsteinSmallDiameter
