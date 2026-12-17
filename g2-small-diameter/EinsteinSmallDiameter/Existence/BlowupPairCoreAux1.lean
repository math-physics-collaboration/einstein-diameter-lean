import EinsteinSmallDiameter.Existence.BlowupCoreSplit2

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set

namespace EinsteinSmallDiameter
namespace Existence

open Models Construction

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

/-- Restriction of a core blow-up sequence to a subsequence. -/
def CoreSeq.comp {H : L2Hyps D α δ} {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M} (S : CoreSeq H i x)
    (φ : ℕ → ℕ) : CoreSeq H (i ∘ φ) (fun n => x (φ n)) where
  t := S.t
  ht := S.ht
  m n := S.m (φ n)
  Ψ n := S.Ψ (φ n)
  y₀ n := S.y₀ (φ n)
  hκ n := S.hκ (φ n)
  hY n := S.hY (φ n)
  charts n := S.charts (φ n)
  atlas n := S.atlas (φ n)

theorem CoreReadConvK.comp_sub {H : L2Hyps D α δ} {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M}
    {S : CoreSeq H i x} {k : ℕ} {η : ∀ n, TauCeti.RoughForm 𝓘₇ (D (i n)).M ℝ k} {φs : ℕ → ℕ}
    {ζ : TauCeti.RoughForm 𝓘₇ (E3 × H.Yc.ah.Y) ℝ k} {κl : ℝ} {yl : H.Yc.ah.Y}
    (h : CoreReadConvK S η φs ζ κl yl) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    CoreReadConvK S η (φs ∘ ψ) ζ κl yl :=
  ⟨h.1.comp hψ.tendsto_atTop, h.2.1.comp hψ.tendsto_atTop, fun t₀ y ε hε =>
    hψ.tendsto_atTop.eventually (h.2.2 t₀ y ε hε)⟩

/-- Hölder bound of the derivative of the limit reading in one chart (degree `k`; the proof of
`core_limit_holder'`). -/
theorem cpc_holder_one (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : CoreSeq H i x) {k : ℕ}
    (η : ∀ n, TauCeti.RoughForm 𝓘₇ (D (i n)).M ℝ k) (hη1 : ∀ n, TauCeti.IsSmoothForm 𝓘₇ 1 (η n))
    (hηb : ∀ n, (H.G.atlas (i n)).weightedNorm 1 δ 0 (η n) ≤ 1) {φs : ℕ → ℕ}
    (hφs : StrictMono φs) {κl : ℝ} {yl : H.Yc.ah.Y}
    {ζ : TauCeti.RoughForm 𝓘₇ (E3 × H.Yc.ah.Y) ℝ k}
    (hconv : CoreReadConvK S η φs ζ κl yl) (q : E3 × H.Yc.ah.Y) :
    ∃ C : ℝ≥0, HolderOnWith C α
      (fderiv ℝ (chartReading (coreChart H.models.chartY q.1 q.2) ζ)) (ball 0 (1 / 8)) := by
  obtain ⟨C, hC⟩ := bcs2_bounded_one H hi S η hη1 hηb q.1 q.2
  have hCφ := hφs.tendsto_atTop.eventually hC
  refine ⟨C, ?_⟩
  refine brc_holderOnWith_of_dist_le fun p hp p' hp' => ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, hn, hn2⟩ := ((hconv.2.2 q.1 q.2 (ε / 2) (half_pos hε)).and hCφ).exists
  set f := fderiv ℝ (coreRdK S η (φs n) q.1 q.2) with hf
  set g := fderiv ℝ (chartReading (coreChart H.models.chartY q.1 q.2) ζ) with hg
  have e1 : dist (f p) (g p) ≤ ε / 2 := by
    have := (hn p (ball_subset_closedBall hp)).2
    exact (dist_eq_norm (f p) (g p)).le.trans this
  have e2 : dist (f p') (g p') ≤ ε / 2 := by
    have := (hn p' (ball_subset_closedBall hp')).2
    exact (dist_eq_norm (f p') (g p')).le.trans this
  have hH := brc_holderOnWith_dist_le (hn2.2.2.mono (ball_subset_ball (by norm_num))) hp hp'
  have := dist_triangle4 (g p) (f p) (f p') (g p')
  rw [dist_comm (g p) (f p)] at this
  linarith

end Existence
end EinsteinSmallDiameter
