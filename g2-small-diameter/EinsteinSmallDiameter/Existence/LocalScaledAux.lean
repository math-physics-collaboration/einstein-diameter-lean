import EinsteinSmallDiameter.Existence.LocalScaledParts
import EinsteinSmallDiameter.Existence.WeightedNorm
import EinsteinSmallDiameter.Existence.HolderBall
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Auxiliary lemmas for the assembly of `lem_localscaled`

* `chartReading_contDiffOn`: the chart reading of a `C¹` form is `C¹` on the chart ball;
* `ScaleAtlas.norm_reading_le_formNorm`: pointwise comparison of the chart reading with `formNorm`
  (reverse of `formNorm_le_chartReading`, at an arbitrary point of the chart ball);
* `localscaled_euclid`: Euclidean gluing of the local interior estimates to the half ball.
-/

open Metric Set
open scoped NNReal ENNReal Manifold ContDiff

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "R7" => EuclideanSpace ℝ (Fin 7)

/-- On the model space `E7` the coordinate expression of a form in any chart is the form. -/
theorem model_inChartAt' (k : ℕ) (v : TauCeti.RoughForm 𝓘₇ E7 ℝ k) (x z : E7) :
    TauCeti.RoughForm.inChartAt v x z = v z := by
  ext w
  rw [TauCeti.RoughForm.inChartAt_apply]
  simp
  rfl

/-- The chart reading of a `C¹` form is `C¹` on the chart ball (local diffeomorphism). -/
theorem chartReading_contDiffOn (D : G2Datum) {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α)
    {k : ℕ} (η : TauCeti.RoughForm 𝓘₇ D.M ℝ k) (hη : TauCeti.IsSmoothForm 𝓘₇ 1 η) (x : D.M) :
    ContDiffOn ℝ 1 (chartReading (A.chart x) η) (ball 0 c₀) := by
  intro p hp
  have hloc : IsLocalDiffeomorphAt 𝓘₇ 𝓘₇ ∞ (A.chart x) p := by
    obtain ⟨e, he⟩ := A.isInvertible x p hp
    exact TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq (s := univ) (A.smooth x).contMDiffOn
      isOpen_univ (mem_univ _) BoundarylessManifold.isInteriorPoint (by simp) (e := e) he
  have hm := (hloc.contMDiffAt_mpullback_form_iff (m := 1) (by simp)).mpr
    (hη.contMDiff.contMDiffAt (x := A.chart x p))
  have hmp : TauCeti.mpullback 𝓘₇ 𝓘₇ (A.chart x) η = chartReading (A.chart x) η := by
    funext q; ext v; exact TauCeti.mpullback_apply _ _ q v
  simp only [hmp] at hm
  have h := TauCeti.RoughForm.contDiffWithinAt_range_inChartAt_of_contMDiffAt (I := 𝓘₇)
    (M := E7) (n := 1) (chartReading (A.chart x) η) hm
  have hp' : (extChartAt 𝓘₇ p) p = p := by simp
  rw [hp'] at h
  have h2 : ContDiffWithinAt ℝ 1 (TauCeti.RoughForm.inChartAt (I := 𝓘₇) (M := E7) (F := ℝ) (k := k)
      (chartReading (A.chart x) η) p) univ p := by simpa using h
  refine (h2.mono (subset_univ _)).congr (fun z _ => ?_) ?_
  · exact (model_inChartAt' k _ p z).symm
  · exact (model_inChartAt' k _ p p).symm


namespace ScaleAtlas

variable {D : G2Datum} {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α)

/-- Point-`p` reverse comparison: `‖ρ(x)^{-k} Φ_x^*u (p)‖ ≤ C₀^{k/2} |u(Φ_x p)|_{g_φ}`. -/
theorem norm_reading_le_formNorm (hc₀ : 0 < c₀) {k : ℕ}
    (u : TauCeti.RoughForm 𝓘(ℝ, E7) D.M ℝ k) (x : D.M) (p : E7) (hp : p ∈ ball (0 : E7) c₀) :
    ‖(D.ρ x)⁻¹ ^ k • chartReading (A.chart x) u p‖ ≤
      C₀ ^ ((k : ℝ) / 2) * formNorm (D.φ (A.chart x p)) (atPoint u (A.chart x p)) := by
  set Φ := A.chart x with hΦ
  obtain ⟨B0', hB0⟩ := A.isInvertible x p hp
  let B0 : E7 ≃L[ℝ] E7 := B0'
  have hB0' : ∀ v : E7, B0 v = mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) Φ p v := fun v => by
    show B0' v = _
    rw [← hB0]; rfl
  set r := (D.ρ x)⁻¹ with hr
  have hrpos : 0 < r := inv_pos.2 (D.ρ_pos x)
  obtain ⟨A', hA'⟩ := D.positive (Φ p)
  rw [stdPhi_eq_phi0] at hA'
  have hA'' : D.φ (Φ p) = pullAlt (A' : E7 →L[ℝ] E7) stdPhi := by rw [stdPhi_eq_phi0]; exact hA'
  have hcomp : ∀ {j : ℕ} (w : TauCeti.RoughForm 𝓘(ℝ, E7) D.M ℝ j),
      chartReading Φ w p = (w (Φ p)).compContinuousLinearMap ((B0 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) := by
    intro j w
    unfold chartReading
    have : (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) Φ p : E7 →L[ℝ] E7) = ((B0 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) := by
      ext v; exact (hB0' v).symm
    rw [this]
  let E : E7 ≃L[ℝ] E7 := ContinuousLinearEquiv.equivOfInverse
    (r • ((A' : E7 →L[ℝ] E7).comp ((B0 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)))
    (((B0.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7).comp (((A'.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7).comp
      (r⁻¹ • ContinuousLinearMap.id ℝ E7)))
    (fun v => by simp [smul_smul, hrpos.ne'])
    (fun v => by simp [smul_smul, hrpos.ne'])
  have hE : ∀ v, E v = r • A' (B0 v) := fun v => by simp [E]
  have hframe : r ^ 3 • chartReading Φ D.φ p = pullAlt (E : E7 →L[ℝ] E7) stdPhi := by
    rw [hcomp, hA'']
    ext v
    change r ^ 3 * stdPhi (fun i => A' (B0 (v i))) = stdPhi (fun i => E (v i))
    have h1 : (fun i => E (v i)) = fun i => r • A' (B0 (v i)) := funext fun i => hE _
    rw [h1]
    have e2 := stdPhi.toContinuousMultilinearMap.map_smul_univ (fun _ => r)
      (fun i => A' (B0 (v i)))
    have e3 : stdPhi (fun i => r • A' (B0 (v i))) = (∏ _i : Fin 3, r) * stdPhi (fun i => A' (B0 (v i))) := e2
    rw [e3]
    simp
  have hmet := A.metric_equiv x p hp
  simp only [hΦ] at hframe
  rw [show (D.ρ x)⁻¹ = r from rfl, hframe] at hmet
  have hmet' : ∀ v, C₀⁻¹ * ‖v‖ ^ 2 ≤ ‖E v‖ ^ 2 ∧ ‖E v‖ ^ 2 ≤ C₀ * ‖v‖ ^ 2 := by
    intro v; have := hmet v; rwa [norm_frame_apply_eq] at this
  have hC : 0 < C₀ := A.C₀_pos hc₀ x
  have hEv : ∀ w, ‖E w‖ ≤ Real.sqrt C₀ * ‖w‖ := by
    intro w
    have h3 := (hmet' w).2
    calc ‖E w‖ = Real.sqrt (‖E w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (C₀ * ‖w‖ ^ 2) := Real.sqrt_le_sqrt h3
      _ = _ := by rw [Real.sqrt_mul hC.le, Real.sqrt_sq (norm_nonneg _)]
  have hnorm : ‖(E : E7 →L[ℝ] E7)‖ ≤ Real.sqrt C₀ :=
    ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) hEv
  have hfn : formNorm (D.φ (Φ p)) (atPoint u (Φ p)) =
      ‖pullAlt ((A'.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (u (Φ p))‖ := by
    rw [hA'', formNorm_eq]; rfl
  have hid : r ^ k • (u (Φ p)).compContinuousLinearMap ((B0 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) =
      (pullAlt ((A'.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (u (Φ p))).compContinuousLinearMap
        (E : E7 →L[ℝ] E7) := by
    ext v
    have h1 : (fun i => A'.symm ((E : E7 →L[ℝ] E7) (v i))) = fun i => r • B0 (v i) := by
      ext i; simp [hE]
    have e2 := (u (Φ p)).toContinuousMultilinearMap.map_smul_univ (fun _ => r) (fun i => B0 (v i))
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e2
    simp only [ContinuousAlternatingMap.smul_apply]
    erw [ContinuousAlternatingMap.compContinuousLinearMap_apply, pullAlt_apply]
    exact ((congrArg (u (Φ p)) h1).trans e2).symm
  rw [hfn, hcomp u, hid]
  refine (ContinuousAlternatingMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Fintype.card_fin]
  have hk : C₀ ^ ((k : ℝ) / 2) = Real.sqrt C₀ ^ k := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hC.le]; congr 1; ring
  rw [hk, mul_comm]
  gcongr

end ScaleAtlas

/-- Hölder continuity with a larger constant. -/
theorem holderOnWith_mono_const {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C C' α : ℝ≥0} {f : X → Y} {s : Set X} (h : HolderOnWith C α f s) (hC : C ≤ C') :
    HolderOnWith C' α f s := fun x hx y hy =>
  (h x hx y hy).trans (by gcongr)

/-- **Euclidean gluing for the half ball.** -/
theorem localscaled_euclid {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {c₀ Λ : ℝ} (hc₀ : 0 < c₀)
    (hc₁ : c₀ < 1) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {A : Fin 7 → R7 → (EuclideanSpace ℝ (Fin 35) →L[ℝ] EuclideanSpace ℝ (Fin 63))}
      {K : Fin 7 → R7 → (EuclideanSpace ℝ (Fin 63) →L[ℝ] EuclideanSpace ℝ (Fin 35))}
      {g : R7 → Matrix (Fin 7) (Fin 7) ℝ}
      {B : R7 → (EuclideanSpace ℝ (Fin 35) →L[ℝ] EuclideanSpace ℝ (Fin 63))}
      {u : R7 → EuclideanSpace ℝ (Fin 35)} {F : R7 → EuclideanSpace ℝ (Fin 63)}
      {Mu Mf : ℝ} {Kf : ℝ≥0},
      (∀ j, ContDiffOn ℝ 1 (A j) (ball 0 c₀)) → (∀ i, ContDiffOn ℝ 1 (K i) (ball 0 c₀)) →
      ContDiffOn ℝ 1 u (ball 0 c₀) →
      (∀ p ∈ ball (0 : R7) c₀, ∀ j, ‖A j p‖ ≤ Λ ∧ ‖K j p‖ ≤ Λ ∧
        ‖fderiv ℝ (A j) p‖ ≤ Λ ∧ ‖fderiv ℝ (K j) p‖ ≤ Λ ∧ ‖B p‖ ≤ Λ) →
      (∀ j, HolderOnWith Λ.toNNReal α (fderiv ℝ (A j)) (ball 0 c₀)) →
      (∀ j, HolderOnWith Λ.toNNReal α (fderiv ℝ (K j)) (ball 0 c₀)) →
      HolderOnWith Λ.toNNReal α B (ball 0 c₀) →
      (∀ p ∈ ball (0 : R7) c₀, ∀ i j, (K i p).comp (A j p) + (K j p).comp (A i p) =
        (2 * g p i j) • ContinuousLinearMap.id ℝ _) →
      (∀ p ∈ ball (0 : R7) c₀, ∀ i j, g p i j = g p j i) →
      (∀ p ∈ ball (0 : R7) c₀, ∀ ξ : Fin 7 → ℝ, Λ⁻¹ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, g p i j * ξ i * ξ j ∧
        ∑ i, ∑ j, g p i j * ξ i * ξ j ≤ Λ * ∑ i, ξ i ^ 2) →
      (∀ p ∈ ball (0 : R7) c₀, ∑ j, A j p (pd u j p) + B p (u p) = F p) →
      (∀ p ∈ ball (0 : R7) c₀, ‖u p‖ ≤ Mu) → (∀ p ∈ ball (0 : R7) c₀, ‖F p‖ ≤ Mf) →
      HolderOnWith Kf α F (ball 0 c₀) →
      (∀ p ∈ ball (0 : R7) (c₀ / 2), ‖fderiv ℝ u p‖ ≤ C * (Mu + Mf + Kf)) ∧
        HolderOnWith (C * (Mu + Mf + Kf)).toNNReal α (fderiv ℝ u) (ball 0 (c₀ / 2)) := by
  obtain ⟨C₁, hC₁, hC⟩ := dirac_interior_estimate_scaled (N := 35) (R := 63) hα hα1
    (lam := Λ⁻¹) (Lam := Λ) (inv_pos.2 hΛ)
  set r : ℝ := c₀ / 4 with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := by rw [hr]; linarith
  have hrα0 : 0 < r ^ (α : ℝ) := Real.rpow_pos_of_pos hr0 _
  have hrα1 : r ^ (α : ℝ) ≤ 1 := Real.rpow_le_one hr0.le hr1 (by positivity)
  have hr1α : r ^ (1 + (α : ℝ)) = r * r ^ (α : ℝ) := by rw [Real.rpow_add hr0, Real.rpow_one]
  have hr1α_le : r ^ (1 + (α : ℝ)) ≤ 1 := Real.rpow_le_one hr0.le hr1 (by positivity)
  have hr1α0 : 0 < r ^ (1 + (α : ℝ)) := Real.rpow_pos_of_pos hr0 _
  have hΛL : Λ ≤ Λ / r ^ (1 + (α : ℝ)) := by
    rw [le_div_iff₀ hr1α0]; nlinarith
  have hLL : Λ.toNNReal ≤ (Λ / r ^ (1 + (α : ℝ))).toNNReal := Real.toNNReal_le_toNNReal hΛL
  refine ⟨C₁ * (1 / r) + C₁ * r ^ (-(1 + (α : ℝ))) + 2 * (C₁ * (1 / r)) * (r / 2) ^ (-(α : ℝ)), by positivity, ?_⟩
  intro A K g B u F Mu Mf Kf hA hK hu hb hAh hKh hBh hcl hsym hell heq hMu hMf hFh
  have hx0 : (0 : R7) ∈ ball (0 : R7) c₀ := mem_ball_self hc₀
  have hMu0 : 0 ≤ Mu := le_trans (norm_nonneg _) (hMu 0 hx0)
  have hMf0 : 0 ≤ Mf := le_trans (norm_nonneg _) (hMf 0 hx0)
  set S : ℝ := Mu + Mf + Kf with hS
  have hS0 : 0 ≤ S := by positivity
  -- local estimate at each centre
  have loc : ∀ p ∈ ball (0 : R7) (c₀ / 2),
      (∀ x ∈ ball p (r / 2), ‖fderiv ℝ u x‖ ≤ C₁ * (Mu / r + Mf + Kf * r ^ (α : ℝ))) ∧
      HolderOnWith (C₁ * (Mu * r ^ (-(1 + (α : ℝ))) + Mf * r ^ (-(α : ℝ)) + Kf)).toNNReal α
        (fderiv ℝ u) (ball p (r / 2)) := by
    intro p hp
    have hsub : ∀ s, s ≤ c₀ / 2 → ball p s ⊆ ball (0 : R7) c₀ := by
      intro s hs y hy
      rw [mem_ball_zero_iff] at hp ⊢
      rw [mem_ball, dist_eq_norm] at hy
      calc ‖y‖ = ‖(y - p) + p‖ := by simp
        _ ≤ ‖y - p‖ + ‖p‖ := norm_add_le _ _
        _ < s + c₀ / 2 := add_lt_add_of_lt_of_lt hy hp
        _ ≤ c₀ := by linarith
    have hsr : ball p r ⊆ ball (0 : R7) c₀ := hsub r (by rw [hr]; linarith)
    have hρ : ball p (c₀ / 3) ⊆ ball (0 : R7) c₀ := hsub _ (by linarith)
    exact hC hr0 hr1 (show r < c₀ / 3 by rw [hr]; linarith) (hu.mono hρ)
      (fun j => (hA j).mono hsr) (fun j => (hK j).mono hsr)
      (fun x hx j => by
        obtain ⟨h1, h2, h3, h4, -⟩ := hb x (hsr hx) j
        exact ⟨h1, h2, by nlinarith [norm_nonneg (fderiv ℝ (A j) x)],
          by nlinarith [norm_nonneg (fderiv ℝ (K j) x)]⟩)
      (fun j => holderOnWith_mono_const ((hAh j).mono hsr) hLL)
      (fun j => holderOnWith_mono_const ((hKh j).mono hsr) hLL)
      (fun x hx i j => hcl x (hsr hx) i j) (fun x hx i j => hsym x (hsr hx) i j)
      (fun x hx ξ => hell x (hsr hx) ξ)
      (fun x hx => by
        have := (hb x (hsr hx) 0).2.2.2.2
        nlinarith [norm_nonneg (B x)])
      (holderOnWith_mono_const (hBh.mono hsr) hLL)
      (fun x hx => heq x (hsr hx)) (fun x hx => hMu x (hsr hx)) (fun x hx => hMf x (hsr hx))
      (hFh.mono hsr)
  have hrneg : 1 ≤ r ^ (-(α : ℝ)) := by
    rw [Real.rpow_neg hr0.le]; exact one_le_inv_iff₀.2 ⟨hrα0, hrα1⟩
  have hrneg1 : r ^ (-(α : ℝ)) ≤ r ^ (-(1 + (α : ℝ))) := by
    rw [Real.rpow_neg hr0.le, Real.rpow_neg hr0.le]
    exact inv_anti₀ hr1α0 (by rw [hr1α]; nlinarith)
  have hrneg2 : 1 ≤ r ^ (-(1 + (α : ℝ))) := hrneg.trans hrneg1
  have hr2α : 0 < (r / 2) ^ (α : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  set Ca := C₁ * (1 / r) with hCa
  set Cb := C₁ * r ^ (-(1 + (α : ℝ))) with hCb
  set Cc := 2 * Ca * (r / 2) ^ (-(α : ℝ)) with hCc
  have hCa0 : 0 ≤ Ca := by positivity
  have hCb0 : 0 ≤ Cb := by positivity
  have hCc0 : 0 ≤ Cc := by positivity
  have hsup : ∀ p ∈ ball (0 : R7) (c₀ / 2), ‖fderiv ℝ u p‖ ≤ Ca * S := by
    intro p hp
    have h := (loc p hp).1 p (mem_ball_self (by positivity))
    refine h.trans ?_
    have e : Ca * S = C₁ * (Mu / r + Mf / r + Kf / r) := by rw [hCa, hS]; field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ hC₁
    have h1 : Mf ≤ Mf / r := by rw [le_div_iff₀ hr0]; nlinarith
    have h2 : (Kf : ℝ) * r ^ (α : ℝ) ≤ Kf / r := by
      rw [le_div_iff₀ hr0]
      have : (Kf : ℝ) * r ^ (α : ℝ) * r ≤ Kf * 1 * 1 := by
        gcongr
      linarith
    linarith
  have hH : ∀ p ∈ ball (0 : R7) (c₀ / 2),
      C₁ * (Mu * r ^ (-(1 + (α : ℝ))) + Mf * r ^ (-(α : ℝ)) + Kf) ≤ Cb * S := by
    intro p _
    rw [hCb, hS, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC₁
    have : (Kf : ℝ) ≤ Kf * r ^ (-(1 + (α : ℝ))) := le_mul_of_one_le_right (by positivity) hrneg2
    have h3 : Mf * r ^ (-(α : ℝ)) ≤ Mf * r ^ (-(1 + (α : ℝ))) := by gcongr
    nlinarith
  have hCS : 0 ≤ (Ca + Cb + Cc) * S := by positivity
  refine ⟨fun p hp => ?_, ?_⟩
  · refine (hsup p hp).trans ?_
    nlinarith [mul_nonneg hCb0 hS0, mul_nonneg hCc0 hS0]
  · rw [show Ca + Cb + Cc = C₁ * (1 / r) + C₁ * r ^ (-(1 + (α : ℝ))) + 2 * (C₁ * (1 / r)) * (r / 2) ^ (-(α : ℝ)) from rfl] at *
    refine holderOnWith_of_dist_le' fun p hp q hq => ?_
    rw [Real.coe_toNNReal _ (by positivity)]
    have hdp : 0 ≤ dist p q ^ (α : ℝ) := by positivity
    by_cases hd : dist p q < r / 2
    · have h := dist_le_of_holderOnWith' (loc p hp).2 (mem_ball_self (by positivity)) (show q ∈ ball p (r / 2) by rwa [mem_ball, dist_comm])
      rw [Real.coe_toNNReal _ (by positivity)] at h
      refine h.trans ?_
      have := hH p hp
      have h5 : Cb * S * dist p q ^ (α : ℝ) ≤ (Ca + Cb + Cc) * S * dist p q ^ (α : ℝ) := by
        have h6 : 0 ≤ (Ca + Cc) * S * dist p q ^ (α : ℝ) := by positivity
        have e : (Ca + Cb + Cc) * S * dist p q ^ (α : ℝ) =
            Cb * S * dist p q ^ (α : ℝ) + (Ca + Cc) * S * dist p q ^ (α : ℝ) := by ring
        rw [e]; linarith
      calc _ ≤ Cb * S * dist p q ^ (α : ℝ) := by gcongr
        _ ≤ _ := h5
    · push_neg at hd
      have h1 : dist (fderiv ℝ u p) (fderiv ℝ u q) ≤ 2 * (Ca * S) := by
        refine (dist_le_norm_add_norm _ _).trans ?_
        linarith [hsup p hp, hsup q hq]
      have h2 : (r / 2) ^ (α : ℝ) ≤ dist p q ^ (α : ℝ) :=
        Real.rpow_le_rpow (by positivity) hd (by positivity)
      have h3 : 1 ≤ (r / 2) ^ (-(α : ℝ)) * dist p q ^ (α : ℝ) := by
        rw [Real.rpow_neg (by positivity), ← div_eq_inv_mul, le_div_iff₀ hr2α]
        simpa using h2
      have h4 : 2 * (Ca * S) ≤ Cc * S * dist p q ^ (α : ℝ) := by
        have : 2 * (Ca * S) * 1 ≤ 2 * (Ca * S) * ((r / 2) ^ (-(α : ℝ)) * dist p q ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
        have e : Cc * S * dist p q ^ (α : ℝ) =
            2 * (Ca * S) * ((r / 2) ^ (-(α : ℝ)) * dist p q ^ (α : ℝ)) := by rw [hCc]; ring
        rw [e]; linarith
      calc _ ≤ 2 * (Ca * S) := h1
        _ ≤ Cc * S * dist p q ^ (α : ℝ) := h4
        _ ≤ _ := by
          have h6 : 0 ≤ (Ca + Cb) * S * dist p q ^ (α : ℝ) := by positivity
          have e : (Ca + Cb + Cc) * S * dist p q ^ (α : ℝ) =
              Cc * S * dist p q ^ (α : ℝ) + (Ca + Cb) * S * dist p q ^ (α : ℝ) := by ring
          rw [e]; linarith

/-- `‖T∘a - T∘b‖ ≤ ‖T‖ ‖a - b‖` for continuous linear maps. -/
theorem dist_comp_le {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (T : G →L[ℝ] H) (a b : E →L[ℝ] G) : dist (T.comp a) (T.comp b) ≤ ‖T‖ * dist a b := by
  rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.comp_sub]
  exact ContinuousLinearMap.opNorm_comp_le _ _

section P4

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Bound of the `C^{1,α}` norm of a function on a set by pointwise real bounds. -/
theorem holderENormOn_one_le_of_bounds {α : ℝ≥0} {s : Set E7} {g : E7 → F} {a b L : ℝ}
    (ha : ∀ p ∈ s, ‖g p‖ ≤ a) (hb : ∀ p ∈ s, ‖fderiv ℝ g p‖ ≤ b)
    (hL : HolderOnWith L.toNNReal α (fderiv ℝ g) s) :
    holderENormOn 1 α s g ≤ ENNReal.ofReal a + ENNReal.ofReal b + ENNReal.ofReal L := by
  rw [holderENormOn_one_eq]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · refine iSup₂_le fun p hp => ?_
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (ha p hp)
  · refine iSup₂_le fun p hp => ?_
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hb p hp)
  · refine holder_domRestrict_le fun p hp q hq => ?_
    refine (hL p hp q hq).trans ?_
    rfl

/-- Weight comparison: `w_δ(x)⁻¹ ≤ 2 w_δ(y)⁻¹` when `ρ(x) ≤ 2ρ(y)` and `δ ∈ [-1, 0]`. -/
theorem w_inv_le_two_mul (D : G2Datum) {δ : ℝ} (hδ : δ ∈ Icc (-1 : ℝ) 0) {x y : D.M}
    (h : D.ρ x ≤ 2 * D.ρ y) : (D.w δ x)⁻¹ ≤ 2 * (D.w δ y)⁻¹ := by
  have hLb : 0 < D.Lb := D.gs_pos.trans (D.gs_lt.trans D.LT_lt)
  rw [ScaleAtlas.w_inv_eq (D := D), ScaleAtlas.w_inv_eq (D := D)]
  have h0 : 0 ≤ -δ := by linarith [hδ.2]
  have h1 : -δ ≤ 1 := by linarith [hδ.1]
  have hy : 0 < D.ρ y / D.Lb := div_pos (D.ρ_pos y) hLb
  calc (D.ρ x / D.Lb) ^ (-δ) ≤ (2 * (D.ρ y / D.Lb)) ^ (-δ) := by
        apply Real.rpow_le_rpow (div_nonneg (D.ρ_pos x).le hLb.le) _ h0
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h hLb.le
    _ = 2 ^ (-δ) * (D.ρ y / D.Lb) ^ (-δ) := Real.mul_rpow (by norm_num) hy.le
    _ ≤ 2 * (D.ρ y / D.Lb) ^ (-δ) := by
        gcongr
        calc (2 : ℝ) ^ (-δ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
          _ = 2 := Real.rpow_one 2

end P4

end Existence
end EinsteinSmallDiameter
