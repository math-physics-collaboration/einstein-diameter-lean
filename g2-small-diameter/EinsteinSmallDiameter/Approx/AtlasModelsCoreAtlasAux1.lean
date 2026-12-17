import EinsteinSmallDiameter.Approx.AtlasModelsTransAux4
import EinsteinSmallDiameter.Existence.ModelAmendments

/-!
# Rescaling of the `Y`-directions of `E7`

`coDil c` multiplies the coordinates `0, 4, 5, 6` (those of `wProj`) by `c` and fixes `1, 2, 3` (those of `tProj`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

/-- The diagonal factor of `coDil c` at the coordinate `i`. -/
noncomputable def coDilD (c : ℝ) (i : Fin 7) : ℝ := if i = 0 ∨ i = 4 ∨ i = 5 ∨ i = 6 then c else 1

/-- The rescaling of the `Y`-directions. -/
noncomputable def coDil (c : ℝ) : E7 →L[ℝ] E7 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => E7.ofFun fun i => coDilD c i * E7.coord i u
      map_add' := fun u v => by ext i; simp [mul_add]
      map_smul' := fun a u => by ext i; simp; ring }

@[simp] theorem coord_coDil (c : ℝ) (i : Fin 7) (u : E7) : E7.coord i (coDil c u) = coDilD c i * E7.coord i u := rfl

theorem coDil_one : coDil 1 = ContinuousLinearMap.id ℝ E7 := by
  ext u i
  simp [coDilD]

theorem coDil_comp (a b : ℝ) (u : E7) : coDil a (coDil b u) = coDil (a * b) u := by
  ext i
  simp only [coord_coDil, coDilD]
  split_ifs <;> simp [mul_assoc]

theorem coord_tProj (u : E7) (j : Fin 3) : (tProj u).ofLp j = E7.coord (![1, 2, 3] j) u := rfl

theorem coord_wProj (u : E7) (j : Fin 4) : (wProj u).ofLp j = E7.coord (![0, 4, 5, 6] j) u := rfl

theorem tProj_coDil (c : ℝ) (u : E7) : tProj (coDil c u) = tProj u := by
  apply PiLp.ext; intro j
  rw [coord_tProj, coord_tProj, coord_coDil]
  fin_cases j <;> simp [coDilD]

theorem wProj_coDil (c : ℝ) (u : E7) : wProj (coDil c u) = c • wProj u := by
  show (wProj (coDil c u) : EuclideanSpace ℝ (Fin 4)) = c • (wProj u : EuclideanSpace ℝ (Fin 4))
  apply PiLp.ext; intro j
  have h1 := coord_wProj (coDil c u) j
  have h2 := coord_wProj u j
  show (wProj (coDil c u) : EuclideanSpace ℝ (Fin 4)).ofLp j = c * (wProj u : EuclideanSpace ℝ (Fin 4)).ofLp j
  rw [h1, coord_coDil]
  have h2' : (wProj u : EuclideanSpace ℝ (Fin 4)).ofLp j = E7.coord (![0, 4, 5, 6] j) u := h2
  rw [h2']
  fin_cases j <;> simp [coDilD]

theorem norm_coDil_le {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) (u : E7) : ‖coDil c u‖ ≤ ‖u‖ := by
  have hd : ∀ i, coDilD c i * coDilD c i ≤ 1 := by
    intro i; unfold coDilD; split_ifs <;> nlinarith
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), E7.norm_sq_eq, E7.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [coord_coDil]
  have := hd i
  nlinarith [mul_self_nonneg (E7.coord i u)]

theorem norm_tProj_le (u : E7) : ‖tProj u‖ ≤ ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), E7.norm_sq_eq]
  have h : ‖tProj u‖ ^ 2 = ∑ j : Fin 3, E7.coord (![1, 2, 3] j) u * E7.coord (![1, 2, 3] j) u := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.norm_eq_abs, sq_abs, sq, coord_tProj]
  rw [h]
  have hinj : Function.Injective (![1, 2, 3] : Fin 3 → Fin 7) := by decide
  rw [← Finset.sum_image (f := fun i : Fin 7 => E7.coord i u * E7.coord i u) (s := (Finset.univ : Finset (Fin 3)))
    (g := ![1, 2, 3]) (fun a _ b _ h => hinj h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => mul_self_nonneg _)

theorem norm_wProj_le (u : E7) : ‖wProj u‖ ≤ ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), E7.norm_sq_eq]
  have h : ‖wProj u‖ ^ 2 = ∑ j : Fin 4, E7.coord (![0, 4, 5, 6] j) u * E7.coord (![0, 4, 5, 6] j) u := by
    have h0 : ‖(wProj u : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = ∑ j, ‖(wProj u : EuclideanSpace ℝ (Fin 4)).ofLp j‖ ^ 2 :=
      EuclideanSpace.norm_sq_eq _
    refine h0.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [Real.norm_eq_abs, sq_abs, sq]
    exact congrArg₂ _ (coord_wProj u j) (coord_wProj u j)
  rw [h]
  have hinj : Function.Injective (![0, 4, 5, 6] : Fin 4 → Fin 7) := by decide
  rw [← Finset.sum_image (f := fun i : Fin 7 => E7.coord i u * E7.coord i u) (s := (Finset.univ : Finset (Fin 4)))
    (g := ![0, 4, 5, 6]) (fun a _ b _ h => hinj h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => mul_self_nonneg _)


local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem opNorm_coDil_le {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) : ‖coDil c‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    rw [one_mul]; exact norm_coDil_le h0 h1 u

/-- Derivatives of a linear map of order `i ≥ 1`: norm `≤ ‖S‖^i` (here `‖S‖ ≤ 1`). -/
theorem iter_linear_le (S : E7 →L[ℝ] E7) (hS : ‖S‖ ≤ 1) (x : E7) {i : ℕ} (hi : 1 ≤ i) :
    ‖iteratedFDeriv ℝ i (fun u => S u) x‖ ≤ 1 ^ i := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  have e := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := fun u : E7 => S u) (x := x) (n := n)
  have hf : fderiv ℝ (fun u : E7 => S u) = fun _ => S := by funext y; exact S.fderiv
  rw [← e, hf]
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    rw [norm_iteratedFDeriv_zero]; simpa using hS
  · rw [iteratedFDeriv_const_of_ne (by omega)]
    simp

theorem coreAtlas_of_model (c₀ A B : ℝ) (α : ℝ≥0) (hα : α ≤ 1) (hc : 0 < c₀) (hc1 : c₀ < 1) (hA : 0 < A) (hB : 0 < B) :
    ∃ r₂ CA : ℝ → ℝ, (∀ r > 0, 0 < r₂ r) ∧
      ∀ {D : G2Datum} {C₀ : ℝ} (At : ScaleAtlas D c₀ C₀ α) {AH : AtiyahHitchinData}
        (Ψ : EuclideanSpace ℝ (Fin 3) → AH.Y → D.M) (m : CoreModel AH) (R s : ℝ), 0 < s →
        (∀ x : D.M, ∃ raw, RawChart D c₀ A x (At.chart x) raw) →
        (∀ t₀ : EuclideanSpace ℝ (Fin 3), ‖t₀‖ ≤ R → ∀ y : AH.Y, AH.r y ≤ R →
          ContMDiff 𝓘₇ 𝓘₇ ∞ (fun p : E7 => Ψ (t₀ + tProj p) (m.chartY y (wProj p))) ∧
          (∀ p ∈ ball (0 : E7) (1 / 2), m.κ / 2 ≤ D.ρ (Ψ (t₀ + tProj p) (m.chartY y (wProj p))) / s) ∧
          ContDiffOn ℝ 3 (fun u : E7 => s⁻¹ ^ 3 • chartReading (fun u : E7 => Ψ (t₀ + tProj u) (m.chartY y (m.κ⁻¹ • wProj u))) D.φ u)
            {u : E7 | ‖tProj u‖ < 1 / 2 ∧ ‖wProj u‖ < m.κ / 2} ∧
          (∀ j ≤ 3, ∀ u ∈ {u : E7 | ‖tProj u‖ < 1 / 2 ∧ ‖wProj u‖ < m.κ / 2},
            ‖iteratedFDeriv ℝ j (fun u : E7 => s⁻¹ ^ 3 • chartReading (fun u : E7 => Ψ (t₀ + tProj u) (m.chartY y (m.κ⁻¹ • wProj u))) D.φ u) u‖ * m.κ ^ j ≤ B) ∧
          (∀ u ∈ {u : E7 | ‖tProj u‖ < 1 / 2 ∧ ‖wProj u‖ < m.κ / 2},
            IsPositive (s⁻¹ ^ 3 • chartReading (fun u : E7 => Ψ (t₀ + tProj u) (m.chartY y (m.κ⁻¹ • wProj u))) D.φ u) ∧
            ∀ w : E7, B⁻¹ * ‖w‖ ^ 2 ≤ ‖frame (s⁻¹ ^ 3 • chartReading (fun u : E7 => Ψ (t₀ + tProj u) (m.chartY y (m.κ⁻¹ • wProj u))) D.φ u) w‖ ^ 2)) →
        CoreAtlasCompat At Ψ m R r₂ CA := by
  obtain ⟨κ₀, hκ₀, C, hC⟩ := transition_of_modelChart c₀ A B hc hc1 hA hB
  set κ1 : ℝ := min κ₀ (1 / 2) with hκ1
  have hκ1pos : 0 < κ1 := lt_min hκ₀ (by norm_num)
  have hκ1le : κ1 ≤ 1 / 2 := min_le_right _ _
  have hκ1κ : κ1 ≤ κ₀ := min_le_left _ _
  set C' : ℝ := max C 0 with hC'
  refine ⟨fun r => κ1 * r / 4, fun r => 30 * ((C' * κ1 / 2) * (4 / (κ1 * r)) ^ 3), fun r hr => by positivity, ?_⟩
  intro D C₀ At AH Ψ m R s hs hraw hall r hr hrκ t₀ ht₀ y hy p hp
  obtain ⟨hsm, hwt, hcd, hjet, hpl⟩ := hall t₀ ht₀ y hy
  have hκ0 := m.κ_pos
  have hκ1' := m.κ_le
  set κ : ℝ := m.κ with hκ
  set Φ : E7 → D.M := fun q => Ψ (t₀ + tProj q) (m.chartY y (wProj q)) with hΦ
  set Φ' : E7 → D.M := fun u => Ψ (t₀ + tProj u) (m.chartY y (κ⁻¹ • wProj u)) with hΦ'
  set S : E7 →L[ℝ] E7 := coDil κ with hS
  have hSn : ∀ q, ‖S q‖ ≤ ‖q‖ := fun q => norm_coDil_le hκ0.le hκ1' q
  have hΦ'S : ∀ q, Φ' (S q) = Φ q := by
    intro q
    simp only [hΦ', hΦ, hS, tProj_coDil, wProj_coDil, smul_smul, inv_mul_cancel₀ hκ0.ne', one_smul]
  have hΦ'eq : Φ' = fun u => Φ (coDil κ⁻¹ u) := by
    funext u
    simp only [hΦ', hΦ, tProj_coDil, wProj_coDil]
  have hΦ's : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ' := by
    rw [hΦ'eq]
    exact hsm.comp (coDil κ⁻¹).contMDiff
  set z : D.M := Φ p with hz
  obtain ⟨raw, hrawc⟩ := hraw z
  have hρz : 0 < D.ρ z := csAux_rho_pos D z
  have hp2 : p ∈ ball (0 : E7) (1 / 2) := ball_subset_ball (by norm_num) hp
  have hℓ : s / D.ρ z ≤ 2 / κ := by
    have h1 := hwt p hp2
    rw [le_div_iff₀ hs] at h1
    rw [div_le_div_iff₀ hρz hκ0]
    nlinarith
  set μ : ℝ := κ1 * r / 2 with hμ
  have hμ0 : 0 < μ := by positivity
  have hμκ : μ ≤ κ / 4 := by rw [hμ]; nlinarith
  have hlμ : s / D.ρ z * μ ≤ κ₀ := by
    have h0 : 0 ≤ s / D.ρ z := by positivity
    calc s / D.ρ z * μ ≤ 2 / κ * μ := by gcongr
      _ = κ1 * r / κ := by rw [hμ]; field_simp
      _ ≤ κ1 * 1 := by rw [div_le_iff₀ hκ0]; nlinarith
      _ ≤ κ₀ := by linarith
  have hSp : Φ' (S p) = z := hΦ'S p
  have hball : ball (S p) μ ⊆ {u : E7 | ‖tProj u‖ < 1 / 2 ∧ ‖wProj u‖ < κ / 2} := by
    intro u hu
    rw [mem_ball_iff_norm] at hu
    have hp' : ‖p‖ < 1 / 4 := by rwa [mem_ball_zero_iff] at hp
    have hu' : u = S p + (u - S p) := by abel
    have hnt : ‖tProj (u - S p)‖ ≤ ‖u - S p‖ := norm_tProj_le _
    have hnw : ‖wProj (u - S p)‖ ≤ ‖u - S p‖ := norm_wProj_le _
    refine ⟨?_, ?_⟩
    · have : tProj u = tProj p + tProj (u - S p) := by
        conv_lhs => rw [hu']
        rw [map_add, hS, tProj_coDil]
      rw [this]
      calc ‖tProj p + tProj (u - S p)‖ ≤ ‖tProj p‖ + ‖tProj (u - S p)‖ := norm_add_le _ _
        _ < 1 / 2 := by have := norm_tProj_le p; linarith
    · have : wProj u = κ • wProj p + wProj (u - S p) := by
        conv_lhs => rw [hu']
        rw [map_add, hS, wProj_coDil]
      rw [this]
      calc ‖κ • wProj p + wProj (u - S p)‖ ≤ ‖κ • wProj p‖ + ‖wProj (u - S p)‖ := norm_add_le _ _
        _ < κ / 2 := by
          rw [norm_smul, Real.norm_of_nonneg hκ0.le]
          have := norm_wProj_le p
          nlinarith
  obtain ⟨τ', hτ0, hτs, hτm, hτj⟩ := hC D z (At.chart z) raw Φ' (S p) s μ hrawc hs hμ0 hlμ hSp
    (hΦ's.contMDiffOn.mono (Set.subset_univ _))
    (hcd.mono hball)
    (fun j hj u hu => by
      have h1 := hjet j hj u (hball hu)
      have : μ ^ j ≤ κ ^ j := pow_le_pow_left₀ hμ0.le (by linarith) j
      calc _ ≤ ‖iteratedFDeriv ℝ j (fun u : E7 => s⁻¹ ^ 3 • chartReading Φ' D.φ u) u‖ * κ ^ j := by gcongr
        _ ≤ B := h1)
    (fun u hu => hpl u (hball hu))
  have hμ2 : μ / 2 = κ1 * r / 4 := by rw [hμ]; ring
  rw [hμ2] at hτs hτm hτj
  have hq0 : 0 < κ1 * r / 4 := by positivity
  set τ : E7 → E7 := fun q => τ' (S q) with hτ
  have hSmaps : Set.MapsTo S (ball p (κ1 * r / 4)) (ball (S p) (κ1 * r / 4)) := by
    intro q hq
    rw [mem_ball_iff_norm] at hq ⊢
    have : S q - S p = S (q - p) := by rw [map_sub]
    rw [this]
    exact (hSn _).trans_lt hq
  have hτc : ContDiffOn ℝ ∞ τ (ball p (κ1 * r / 4)) := hτs.comp S.contDiff.contDiffOn hSmaps
  refine ⟨τ, hτ0, fun q hq => ?_, ?_, hτc.of_le (by simp)⟩
  · obtain ⟨h1, h2⟩ := hτm (S q) (hSmaps hq)
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff] at h1 ⊢; linarith
    · have hn : ‖τ' (S q)‖ ≤ c₀ := by rw [mem_ball_zero_iff] at h1; linarith
      show At.chart z (τ' (S q)) = Φ q
      rw [hrawc.eq, acpt_sqBall_eq hc hn, h2, hΦ'S]
  · have hS1 : ‖S‖ ≤ 1 := opNorm_coDil_le hκ0.le hκ1'
    have hρ1 : κ1 * r / 4 ≤ 1 := by nlinarith
    set B' : ℝ := (C' * κ1 / 2) * (4 / (κ1 * r)) ^ 3 with hB'
    have hB'0 : 0 ≤ B' := by positivity
    have hjB : ∀ j ≤ 3, ∀ x ∈ ball (S p) (κ1 * r / 4), ‖iteratedFDeriv ℝ j τ' x‖ ≤ B' := by
      intro j hj x hx
      have h1 := hτj j hj x hx
      have hCl : C * (s / D.ρ z) * (κ1 * r / 4) ≤ C' * κ1 / 2 := by
        have h0 : 0 ≤ s / D.ρ z := by positivity
        calc C * (s / D.ρ z) * (κ1 * r / 4) ≤ C' * (s / D.ρ z) * (κ1 * r / 4) := by gcongr; exact le_max_left _ _
          _ ≤ C' * (2 / κ) * (κ1 * r / 4) := by gcongr
          _ = C' * κ1 * (r / κ) / 2 := by field_simp; ring
          _ ≤ C' * κ1 * 1 / 2 := by
              have : r / κ ≤ 1 := by rw [div_le_one hκ0]; exact hrκ
              have hC0 : 0 ≤ C' * κ1 := by positivity
              gcongr
          _ = C' * κ1 / 2 := by ring
      have hpw : (κ1 * r / 4) ^ 3 ≤ (κ1 * r / 4) ^ j := pow_le_pow_of_le_one hq0.le (by linarith) hj
      have hpj : 0 < (κ1 * r / 4) ^ j := by positivity
      have h2 : ‖iteratedFDeriv ℝ j τ' x‖ ≤ (C' * κ1 / 2) / (κ1 * r / 4) ^ j := by
        rw [le_div_iff₀ hpj]; exact h1.trans hCl
      refine h2.trans ?_
      calc (C' * κ1 / 2) / (κ1 * r / 4) ^ j ≤ (C' * κ1 / 2) / (κ1 * r / 4) ^ 3 := by
            have hC0 : 0 ≤ C' * κ1 / 2 := by positivity
            gcongr
        _ = _ := by rw [hB']; field_simp
    have hdiff : ContDiffOn ℝ 3 τ' (ball (S p) (κ1 * r / 4)) := hτs.of_le (by simp)
    have hjτ : ∀ j ≤ 3, ∀ x ∈ ball p (κ1 * r / 4), ‖iteratedFDeriv ℝ j τ x‖ ≤ 6 * B' := by
      intro j hj x hx
      have hmain := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := τ') (f := fun q : E7 => S q)
        (n := j) (s := ball p (κ1 * r / 4)) (t := ball (S p) (κ1 * r / 4)) (x := x) (N := 3) (C := B') (D := 1)
        hdiff S.contDiff.contDiffOn (by exact_mod_cast hj) isOpen_ball.uniqueDiffOn isOpen_ball.uniqueDiffOn
        hSmaps hx
        (fun i hi => by
          rw [iteratedFDerivWithin_of_isOpen i isOpen_ball (hSmaps hx)]
          exact hjB i (hi.trans hj) _ (hSmaps hx))
        (fun i h1 hi => by
          rw [iteratedFDerivWithin_of_isOpen i isOpen_ball hx]
          exact iter_linear_le S hS1 x h1)
      rw [iteratedFDerivWithin_of_isOpen j isOpen_ball hx] at hmain
      have hfac : ((j.factorial : ℕ) : ℝ) ≤ 6 := by
        interval_cases j <;> norm_num [Nat.factorial]
      calc _ ≤ ((j.factorial : ℕ) : ℝ) * B' * 1 ^ j := hmain
        _ ≤ 6 * B' * 1 ^ j := by gcongr
        _ = 6 * B' := by ring
    have := atg_holder2_of_jets hα hρ1 (by positivity : 0 ≤ 6 * B') (hτc.of_le (by simp)) hjτ
    refine this.trans (ENNReal.ofReal_le_ofReal (le_of_eq (by rw [hB']; ring)))

end Approx
end EinsteinSmallDiameter
