import EinsteinSmallDiameter.Existence.BlowupReadingsAuxC1
import EinsteinSmallDiameter.Existence.SpacesWeighted

/-!
# Helpers of `BlowupReadings.lean` (C, 2): local `C^{1,α}` data of readings

* `BrcData`: pointwise data (bounds of `f`, `Df`, Hölder estimate of `Df`) on a set;
  `brcData_of_N1` (from `holderENormOn 1`), `brcData_smul_local` (scalar multiples),
  `brcData_patch` (local estimates on balls of fixed radius give one on the union);
* `brc_chartReading_comp` (chain rule `(Φ ∘ τ)^* u = τ^* Φ^* u`);
* `BrcSpec`, `brcSpec_exists`: `pullAlt_comp_holder_bound'` with `K ≥ 0` as a predicate;
* `brc_reading_local`: a reading in a map `Ψ = Φ_z ∘ τ` (atlas chart `Φ_z`) has `C^{1,α}` data
  `λ K (1+CT)^{k+2}` on the ball where `Ψ = Φ_z ∘ τ`, `λ = w(z)/w(x) (ρ(z)/ρ(x))^k`.
-/

open Metric Set Filter
open scoped NNReal ENNReal Manifold ContDiff Topology

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pointwise data of a `C^{1,α}` bound on a set `s`: bounds of `f` and `Df` and a Hölder estimate of `Df`. -/
def BrcData (α : ℝ≥0) (f : E7 → F) (s : Set E7) (Y : ℝ) : Prop :=
  (∀ q ∈ s, ‖f q‖ ≤ Y ∧ ‖fderiv ℝ f q‖ ≤ Y) ∧ HolderOnWith Y.toNNReal α (fderiv ℝ f) s

/-- Real-valued form of a Hölder bound (copy of `holderOnWith_dist_le`, avoids importing `GenericSchauderAux`). -/
theorem brc_holderOnWith_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C r : ℝ≥0} {f : X → Y} {s : Set X} (h : HolderOnWith C r f s) {x y : X} (hx : x ∈ s)
    (hy : y ∈ s) : dist (f x) (f y) ≤ C * dist x y ^ (r : ℝ) := by
  have := h x hx y hy
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)] at this
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this

/-- Converse of `brc_holderOnWith_dist_le`. -/
theorem brc_holderOnWith_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C r : ℝ≥0} {f : X → Y} {s : Set X}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ C * dist x y ^ (r : ℝ)) : HolderOnWith C r f s := by
  intro x hx y hy
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (h x hx y hy)

/-- `holderENormOn 1 α s P ≤ ofReal X` gives `BrcData α P s X` (`X ≥ 0`). -/
theorem brcData_of_N1 {α : ℝ≥0} {P : E7 → F} {s : Set E7} {X : ℝ} (hX : 0 ≤ X)
    (h : holderENormOn 1 α s P ≤ ENNReal.ofReal X) : BrcData α P s X := by
  rw [holderENormOn_one_eq] at h
  have h0 : (⨆ x ∈ s, ‖P x‖ₑ) ≤ ENNReal.ofReal X := le_trans le_self_add (le_trans le_self_add h)
  have h1 : (⨆ x ∈ s, ‖fderiv ℝ P x‖ₑ) ≤ ENNReal.ofReal X :=
    le_trans le_add_self (le_trans le_self_add h)
  have h2 : eHolderNorm α (s.domRestrict (fderiv ℝ P)) ≤ ENNReal.ofReal X := le_trans le_add_self h
  refine ⟨fun q hq => ⟨?_, ?_⟩, fun a ha b hb => ?_⟩
  · have := (le_iSup₂ (f := fun x (_ : x ∈ s) => ‖P x‖ₑ) q hq).trans h0
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hX] at this
  · have := (le_iSup₂ (f := fun x (_ : x ∈ s) => ‖fderiv ℝ P x‖ₑ) q hq).trans h1
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hX] at this
  · refine (edist_le_holder_domRestrict (α := α) (s := s) (fderiv ℝ P) ha hb).trans ?_
    exact mul_le_mul' h2 le_rfl

/-- `BrcData` of `f = lam • P` on an open set. -/
theorem brcData_smul_local {α : ℝ≥0} {f P : E7 → F} {s : Set E7} (hs : IsOpen s) {lam X : ℝ}
    (hlam : 0 ≤ lam) (hX : 0 ≤ X) (hf : ∀ q ∈ s, f q = lam • P q) (hP : BrcData α P s X) :
    BrcData α f s (lam * X) := by
  have hev : ∀ q ∈ s, f =ᶠ[nhds q] lam • P := fun q hq =>
    Filter.eventually_of_mem (hs.mem_nhds hq) hf
  have hd : ∀ q ∈ s, fderiv ℝ f q = lam • fderiv ℝ P q := fun q hq => by
    rw [(hev q hq).fderiv_eq, fderiv_const_smul_field]; rfl
  refine ⟨fun q hq => ⟨?_, ?_⟩, fun a ha b hb => ?_⟩
  · rw [hf q hq, norm_smul, Real.norm_of_nonneg hlam]
    exact mul_le_mul_of_nonneg_left (hP.1 q hq).1 hlam
  · rw [hd q hq, norm_smul, Real.norm_of_nonneg hlam]
    exact mul_le_mul_of_nonneg_left (hP.1 q hq).2 hlam
  · rw [hd a ha, hd b hb, eDist_eq_eNorm_sub, ← smul_sub, eNorm_smul, Real.eNorm_of_nonneg hlam,
      ← eDist_eq_eNorm_sub]
    have := hP.2 a ha b hb
    calc _ ≤ ENNReal.ofReal lam * (↑X.toNNReal * edist a b ^ (α : ℝ)) := mul_le_mul' le_rfl this
      _ = _ := by
        rw [← mul_assoc, show ((lam * X).toNNReal : ℝ≥0∞) = ENNReal.ofReal (lam * X) from rfl,
          ENNReal.ofReal_mul hlam]
        rfl

/-- Local `BrcData` on all balls `ball q ρ'`, `q ∈ s`, gives bounds and a Hölder estimate on `s` with the explicit constant `(X + 2 X ρ'^{-α})`. -/
theorem brcData_patch {α : ℝ≥0} {f : E7 → F} {s : Set E7} {ρ' X : ℝ} (hρ : 0 < ρ') (hX : 0 ≤ X)
    (h : ∀ q ∈ s, BrcData α f (ball q ρ') X) :
    (∀ q ∈ s, ‖f q‖ ≤ (X + 2 * X * (ρ' ^ (-(α : ℝ)))).toNNReal ∧
      ‖fderiv ℝ f q‖ ≤ (X + 2 * X * (ρ' ^ (-(α : ℝ)))).toNNReal) ∧
      HolderOnWith (X + 2 * X * (ρ' ^ (-(α : ℝ)))).toNNReal α (fderiv ℝ f) s := by
  refine ⟨fun q hq => ?_, ?_⟩
  · have := (h q hq).1 q (mem_ball_self hρ)
    have h1 : X ≤ X + 2 * X * (ρ' ^ (-(α : ℝ))) := by
      have : 0 ≤ 2 * X * (ρ' ^ (-(α : ℝ))) := by positivity
      linarith
    exact ⟨this.1.trans (h1.trans (Real.le_coe_toNNReal _)), this.2.trans (h1.trans (Real.le_coe_toNNReal _))⟩
  · refine brc_holderOnWith_of_dist_le fun a ha b hb => ?_
    have hpos : 0 ≤ X + 2 * X * (ρ' ^ (-(α : ℝ))) := by positivity
    rw [Real.coe_toNNReal _ hpos]
    by_cases hab : dist a b < ρ'
    · have := brc_holderOnWith_dist_le (h a ha).2 (mem_ball_self hρ) (mem_ball.2 (by rwa [dist_comm]) : b ∈ ball a ρ')
      refine this.trans ?_
      rw [Real.coe_toNNReal _ hX]
      have : 0 ≤ 2 * X * (ρ' ^ (-(α : ℝ))) := by positivity
      have h0 : 0 ≤ dist a b ^ (α : ℝ) := by positivity
      nlinarith
    · push Not at hab
      have hb1 := ((h a ha).1 a (mem_ball_self hρ)).2
      have hb2 := ((h b hb).1 b (mem_ball_self hρ)).2
      have hd : dist (fderiv ℝ f a) (fderiv ℝ f b) ≤ 2 * X := by
        rw [dist_eq_norm]; linarith [norm_sub_le (fderiv ℝ f a) (fderiv ℝ f b)]
      have hq : 1 ≤ (dist a b / ρ') ^ (α : ℝ) :=
        Real.one_le_rpow ((one_le_div hρ).2 hab) (by positivity)
      have : (dist a b / ρ') ^ (α : ℝ) = dist a b ^ (α : ℝ) * ρ' ^ (-(α : ℝ)) := by
        rw [Real.div_rpow dist_nonneg hρ.le, Real.rpow_neg hρ.le, div_eq_mul_inv]
      have h3 : 2 * X ≤ 2 * X * (dist a b ^ (α : ℝ) * ρ' ^ (-(α : ℝ))) := by
        rw [← this]; nlinarith
      have h4 : 0 ≤ X * dist a b ^ (α : ℝ) := by positivity
      nlinarith

/-- `BrcData` is monotone in the constant. -/
theorem brcData_mono {α : ℝ≥0} {f : E7 → F} {s : Set E7} {Y Y' : ℝ} (h : Y ≤ Y')
    (hf : BrcData α f s Y) : BrcData α f s Y' :=
  ⟨fun q hq => ⟨(hf.1 q hq).1.trans h, (hf.1 q hq).2.trans h⟩, fun a ha b hb =>
    (hf.2 a ha b hb).trans (mul_le_mul' (ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal h)) le_rfl)⟩

/-- Chain rule for chart readings: `(Φ ∘ τ)^* u = τ^* (Φ^* u)` at a point of differentiability of `τ`. -/
theorem brc_chartReading_comp {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘₇ ∞ M]
    {k : ℕ} (Φ : E7 → M) (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ) (τ : E7 → E7) (u : TauCeti.RoughForm 𝓘₇ M ℝ k)
    (q : E7) (hτ : DifferentiableAt ℝ τ q) :
    chartReading (Φ ∘ τ) u q = pullAlt (fderiv ℝ τ q) (chartReading Φ u (τ q)) := by
  have h1 : MDifferentiableAt 𝓘₇ 𝓘₇ Φ (τ q) := (hΦ.mdifferentiable (by simp)) _
  have h2 : MDifferentiableAt 𝓘₇ 𝓘₇ τ q := hτ.mdifferentiableAt
  unfold chartReading
  rw [mfderiv_comp q h1 h2, mfderiv_eq_fderiv]
  ext v
  rfl


/-- The estimate of `pullAlt_comp_holder_bound'` with a constant `K ≥ 0`, as a predicate. -/
def BrcSpec (k : ℕ) (α : ℝ≥0) (K : ℝ) : Prop :=
  ∀ (c : E7) (ρ CT Cg : ℝ) (B' : Set E7) (τ : E7 → E7) (g : E7 → Alt k),
      ρ ≤ 1 → 0 ≤ CT → 0 ≤ Cg → IsOpen B' → ContDiffOn ℝ 2 τ (ball c ρ) →
      holderENormOn 2 α (ball c ρ) τ ≤ ENNReal.ofReal CT → (∀ q ∈ ball c ρ, τ q ∈ B') →
      ContDiffOn ℝ 1 g B' → holderENormOn 1 α B' g ≤ ENNReal.ofReal Cg →
      holderENormOn 1 α (ball c ρ) (fun q => pullAlt (fderiv ℝ τ q) (g (τ q))) ≤
        ENNReal.ofReal (K * (1 + CT) ^ (k + 2) * Cg)

theorem brcSpec_exists (k : ℕ) {α : ℝ≥0} (hα : α ≤ 1) : ∃ K : ℝ, 0 ≤ K ∧ BrcSpec k α K := by
  obtain ⟨K, hK⟩ := pullAlt_comp_holder_bound' k hα
  refine ⟨max K 0, le_max_right _ _, fun c ρ CT Cg B' τ g hρ hCT hCg hB' h2 hN hm hg hgN => ?_⟩
  refine (hK c ρ CT Cg B' τ g hρ hCT hB' h2 hN hm hg hgN).trans (ENNReal.ofReal_le_ofReal ?_)
  have : 0 ≤ (1 + CT) ^ (k + 2) * Cg := by positivity
  nlinarith [le_max_left K 0]

/-- Local form of a reading in a map factoring through an atlas chart. -/
theorem brc_reading_local {D : G2Datum} {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α) {δ : ℝ}
    {k : ℕ} {K : ℝ} (hK : BrcSpec k α K) (hK0 : 0 ≤ K) (x : D.M) {Ψ : E7 → D.M}
    {η : TauCeti.RoughForm 𝓘₇ D.M ℝ k} (hη1 : TauCeti.IsSmoothForm 𝓘₇ 1 η)
    (hηb : A.weightedNorm 1 δ 0 η ≤ 1) {p : E7} {ρ' CT : ℝ} (hρ : ρ' ≤ 1) (hCT : 0 ≤ CT)
    {τ : E7 → E7} (h2 : ContDiffOn ℝ 2 τ (ball p ρ'))
    (hN : holderENormOn 2 α (ball p ρ') τ ≤ ENNReal.ofReal CT) {z : D.M}
    (hτ : ∀ q ∈ ball p ρ', τ q ∈ ball (0 : E7) c₀ ∧ A.chart z (τ q) = Ψ q) :
    BrcData α ((fun q => ((D.w δ x)⁻¹ * (D.ρ x)⁻¹ ^ k) • chartReading Ψ η q)) (ball p ρ')
      ((D.w δ z / D.w δ x * (D.ρ z / D.ρ x) ^ k) * (K * (1 + CT) ^ (k + 2))) := by
  have hLb : 0 < D.Lb := D.gs_pos.trans (D.gs_lt.trans D.LT_lt)
  have hwz : 0 < D.w δ z := Real.rpow_pos_of_pos (div_pos (D.ρ_pos z) hLb) _
  have hwx : 0 < D.w δ x := Real.rpow_pos_of_pos (div_pos (D.ρ_pos x) hLb) _
  have hρz := D.ρ_pos z
  have hρx := D.ρ_pos x
  set g : E7 → Alt k := fun y => ((D.w δ z)⁻¹ * (D.ρ z)⁻¹ ^ k) • chartReading (A.chart z) η y with hg
  have hg1 : ContDiffOn ℝ 1 g (ball (0 : E7) c₀) :=
    ((contDiff_chartReading _ (A.smooth z) η hη1).const_smul _).contDiffOn
  have hgN : holderENormOn 1 α (ball (0 : E7) c₀) g ≤ ENNReal.ofReal 1 := by
    have hg' : g = (D.w δ z)⁻¹ • (fun y => (D.ρ z)⁻¹ ^ k • chartReading (A.chart z) η y) := by
      funext y; simp only [hg, Pi.smul_apply, smul_smul]
    rw [hg']
    refine (brc_smul α _ _ (inv_nonneg.2 hwz.le)).trans ?_
    have := (le_iSup (fun x => ENNReal.ofReal ((D.w δ x)⁻¹ * D.ρ x ^ (0 : ℝ)) *
      holderENormOn 1 α (ball (0 : E7) c₀) (fun p => (D.ρ x)⁻¹ ^ k • chartReading (A.chart x) η p)) z).trans hηb
    simpa using this
  have hP := hK p ρ' CT 1 (ball (0 : E7) c₀) τ g hρ hCT zero_le_one isOpen_ball h2 hN
    (fun q hq => (hτ q hq).1) hg1 hgN
  have hPd := brcData_of_N1 (by positivity) hP
  have hlam : 0 ≤ D.w δ z / D.w δ x * (D.ρ z / D.ρ x) ^ k := by positivity
  have hX : 0 ≤ K * (1 + CT) ^ (k + 2) * 1 := by positivity
  have := brcData_smul_local (f := (fun q => ((D.w δ x)⁻¹ * (D.ρ x)⁻¹ ^ k) • chartReading Ψ η q))
    (P := fun q => pullAlt (fderiv ℝ τ q) (g (τ q))) isOpen_ball hlam hX ?_ hPd
  · simpa using this
  · intro q hq
    have hτd : DifferentiableAt ℝ τ q :=
      (h2.differentiableOn (by norm_num) q hq).differentiableAt (isOpen_ball.mem_nhds hq)
    have hev : Ψ =ᶠ[nhds q] A.chart z ∘ τ :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hq) fun y hy => ((hτ y hy).2).symm
    have hcr : chartReading Ψ η q = chartReading (A.chart z ∘ τ) η q := by
      unfold chartReading
      rw [hev.mfderiv_eq, hev.eq_of_nhds]
      rfl
    have hcr2 : chartReading (A.chart z) η (τ q) = (D.w δ z * D.ρ z ^ k) • g (τ q) := by
      simp only [hg, smul_smul]
      have : D.w δ z * D.ρ z ^ k * ((D.w δ z)⁻¹ * (D.ρ z)⁻¹ ^ k) = 1 := by
        calc _ = (D.w δ z * (D.w δ z)⁻¹) * (D.ρ z ^ k * (D.ρ z)⁻¹ ^ k) := by ring
          _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hwz.ne', mul_inv_cancel₀ hρz.ne']; simp
      rw [this, one_smul]
    show ((D.w δ x)⁻¹ * (D.ρ x)⁻¹ ^ k) • chartReading Ψ η q = _
    rw [hcr, brc_chartReading_comp _ (A.smooth z) τ η q hτd, hcr2]
    have hps : ∀ (c : ℝ) (w : Alt k), pullAlt (fderiv ℝ τ q) (c • w) = c • pullAlt (fderiv ℝ τ q) w :=
      fun c w => by ext v; rfl
    rw [hps, smul_smul]
    congr 1
    rw [div_pow, inv_pow]
    field_simp

end Existence
end EinsteinSmallDiameter
