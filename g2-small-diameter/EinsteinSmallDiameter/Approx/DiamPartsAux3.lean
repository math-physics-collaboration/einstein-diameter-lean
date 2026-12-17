import EinsteinSmallDiameter.Approx.DiamPartsAux2

/-!
# Helpers for `diam_core`, part 3: lift of a curve of `Y` to the core cover, compactness

* `dpcLift`, `dpcLift_smooth`, `dpcLift_mfderiv`: the curve `t ↦ (n, γ t)` of the core cover is `C¹` on `[0,T]` when
  `g_s r_Y(γ t) < r₁` there, with velocity `e37 (0, γ')` at interior points (`Existence.CoreProduct.mfderiv_incl`);
* `dpd_limit`: if for every `n` there is a point with `r ≥ c − 1/(n+1)` within distance `ℓ` of `x`, there is one with
  `r ≥ c` (closed balls are closed, `D.M` compact).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Set

namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil
open Existence.CoreProduct

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- The lift `t ↦ (n, γ t)` of a curve of `Y` to the core cover (junk value `q₀` where `g_s r_Y ≥ r₁`). -/
noncomputable def dpcLift (P : Params) (AH : AtiyahHitchinData) (n : E3) (γ : ℝ → AH.Y) (q₀ : CoreCover P AH)
    (t : ℝ) : CoreCover P AH :=
  if h : P.gs * AH.r (γ t) < P.r1 then ⟨(n, γ t), h⟩ else q₀

theorem dpcLift_val (P : Params) (AH : AtiyahHitchinData) (n : E3) (γ : ℝ → AH.Y) (q₀ : CoreCover P AH)
    (t : ℝ) (h : P.gs * AH.r (γ t) < P.r1) : ((dpcLift P AH n γ q₀ t : CoreCover P AH) : E3 × AH.Y) = (n, γ t) := by
  simp [dpcLift, h]

/-- The lifted curve is `C¹` on `[0,T]`, and its velocity at an interior point is `e37 (0, γ')`. -/
theorem dpcLift_smooth (P : Params) (Y : CoreY) (n : E3) (γ : ℝ → Y.ah.Y) (q₀ : CoreCover P Y.ah)
    (T : ℝ) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘₄ 1 γ (Icc 0 T))
    (hr : ∀ t ∈ Icc 0 T, P.gs * Y.ah.r (γ t) < P.r1) :
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘₇ 1 (dpcLift P Y.ah n γ q₀) (Icc 0 T) := by
  intro t ht
  rw [← TauCeti.ContMDiffWithinAt.subtypeVal_comp_iff (coreCoverOpens P Y.ah)]
  have h1 : ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘₇ 1 (incl Y n ∘ γ) (Icc 0 T) t :=
    ((show ContMDiff 𝓘₄ 𝓘₇ 1 (incl Y n) from (contMDiff_incl_aux Y n).of_le (by simp)) (γ t)).contMDiffWithinAt.comp t (hγ t ht) (mapsTo_univ _ _)
  refine h1.congr (fun t' ht' ↦ ?_) ?_
  · exact dpcLift_val P Y.ah n γ q₀ t' (hr t' ht')
  · exact dpcLift_val P Y.ah n γ q₀ t (hr t ht)

theorem dpcLift_mfderiv (P : Params) (Y : CoreY) (n : E3) (γ : ℝ → Y.ah.Y) (q₀ : CoreCover P Y.ah)
    (T : ℝ) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘₄ 1 γ (Icc 0 T))
    (hr : ∀ t ∈ Icc 0 T, P.gs * Y.ah.r (γ t) < P.r1) (t : ℝ) (ht : t ∈ Ioo 0 T) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘₇ (dpcLift P Y.ah n γ q₀) t 1 = e37 (0, mfderiv 𝓘(ℝ, ℝ) 𝓘₄ γ t 1) := by
  have hnhds : Icc 0 T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hγt : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘₄ 1 γ t := hγ.contMDiffAt hnhds
  have hev : (Subtype.val ∘ dpcLift P Y.ah n γ q₀) =ᶠ[𝓝 t] (incl Y n ∘ γ) := by
    filter_upwards [hnhds] with t' ht'
    exact dpcLift_val P Y.ah n γ q₀ t' (hr t' ht')
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘₇ (dpcLift P Y.ah n γ q₀) t 1 =
      mfderiv 𝓘(ℝ, ℝ) 𝓘₇ (Subtype.val ∘ dpcLift P Y.ah n γ q₀) t 1 :=
    (TauCeti.Manifold.mfderiv_subtype_val_comp_apply (U := coreCoverOpens P Y.ah) (f := dpcLift P Y.ah n γ q₀)
      (x := t) (1 : ℝ)).symm
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘₇ (Subtype.val ∘ dpcLift P Y.ah n γ q₀) t = mfderiv 𝓘(ℝ, ℝ) 𝓘₇ (incl Y n ∘ γ) t :=
    hev.mfderiv_eq
  have hinc : MDifferentiableAt 𝓘₄ 𝓘₇ (incl Y n) (γ t) :=
    ((show ContMDiff 𝓘₄ 𝓘₇ 1 (incl Y n) from (contMDiff_incl_aux Y n).of_le (by simp)) (γ t)).mdifferentiableAt one_ne_zero
  have h3 := mfderiv_comp t hinc (hγt.mdifferentiableAt one_ne_zero)
  exact h1.trans ((congrArg (fun L => L (1 : ℝ)) h2).trans
    ((congrArg (fun L => L (1 : ℝ)) h3).trans (mfderiv_incl Y n (γ t) _)))

/-- **Compactness lemma for the core escape.** If for every `n` there is a point `z` with `r z ≥ c − 1/(n+1)` at
distance `≤ ℓ` from `x`, then there is a point with `r z ≥ c` at distance `≤ ℓ` from `x` (balls `{d(x,·) ≤ ℓ}` are
closed, `D.M` is compact). -/
theorem dpd_limit (D : G2Datum) (x : D.M) (c : ℝ) (ℓ : ℝ≥0∞)
    (h : ∀ n : ℕ, ∃ z : D.M, c - 1 / ((n : ℝ) + 1) ≤ D.r z ∧
      riemannianEDist 𝓘(ℝ, E7) (TauCeti.WithMetric.toWithMetric (Assembly.formMetric D) x)
        (TauCeti.WithMetric.toWithMetric (Assembly.formMetric D) z) ≤ ℓ) :
    ∃ z : D.M, c ≤ D.r z ∧
      riemannianEDist 𝓘(ℝ, E7) (TauCeti.WithMetric.toWithMetric (Assembly.formMetric D) x)
        (TauCeti.WithMetric.toWithMetric (Assembly.formMetric D) z) ≤ ℓ := by
  set W := TauCeti.WithMetric (Assembly.formMetric D) with hW
  set w0 : W := TauCeti.WithMetric.toWithMetric (Assembly.formMetric D) x
  have hcl : IsClosed {y : W | riemannianEDist 𝓘(ℝ, E7) w0 y ≤ ℓ} := by
    rw [← isOpen_compl_iff]
    rw [isOpen_iff_mem_nhds]
    intro y hy
    have hy' : ℓ < riemannianEDist 𝓘(ℝ, E7) w0 y := by simpa using hy
    obtain ⟨ε, hε, hlt⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 hy'
    filter_upwards [eventually_riemannianEDist_lt 𝓘(ℝ, E7) y (ENNReal.coe_pos.2 hε)] with z hz
    simp only [mem_compl_iff, mem_ofPred_eq, not_le]
    by_contra hcon
    push Not at hcon
    have t1 := riemannianEDist_triangle (I := 𝓘(ℝ, E7)) (x := w0) (y := z) (z := y)
    rw [riemannianEDist_comm (x := z) (y := y)] at t1
    have : riemannianEDist 𝓘(ℝ, E7) w0 y < ℓ + ε := by
      refine t1.trans_lt ?_
      exact ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top (ne_top_of_lt hy') hcon) hcon hz
    exact absurd this (not_lt.2 hlt.le)
  have hr : Continuous (fun w : W => D.r w.ofWithMetric) :=
    D.r_cont.comp (TauCeti.WithMetric.contMDiff_ofWithMetric (k := 1)).continuous
  set S : ℕ → Set W := fun n ↦ {w : W | c - 1 / ((n : ℝ) + 1) ≤ D.r w.ofWithMetric} ∩
    {y : W | riemannianEDist 𝓘(ℝ, E7) w0 y ≤ ℓ} with hS
  have hSc : ∀ n, IsClosed (S n) := fun n ↦
    (isClosed_le continuous_const hr).inter hcl
  have hSm : ∀ n, S (n + 1) ⊆ S n := by
    intro n w hw
    have h1 : c - 1 / (((n + 1 : ℕ) : ℝ) + 1) ≤ D.r w.ofWithMetric := hw.1
    refine ⟨?_, hw.2⟩
    have : (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
      push_cast
      apply one_div_le_one_div_of_le (by positivity); linarith
    show c - 1 / ((n : ℝ) + 1) ≤ D.r w.ofWithMetric
    linarith
  have hSn : ∀ n, (S n).Nonempty := by
    intro n
    obtain ⟨z, hz1, hz2⟩ := h n
    exact ⟨TauCeti.WithMetric.toWithMetric _ z, hz1, hz2⟩
  obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S hSm hSn
    (hSc 0).isCompact hSc
  refine ⟨w.ofWithMetric, ?_, (mem_iInter.1 hw 0).2⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
  have := (mem_iInter.1 hw n).1
  simp only [mem_ofPred_eq] at this
  linarith

end Approx
end EinsteinSmallDiameter
