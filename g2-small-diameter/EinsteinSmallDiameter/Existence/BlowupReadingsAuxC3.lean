import EinsteinSmallDiameter.Existence.BlowupReadingsAuxC2
import EinsteinSmallDiameter.Existence.BlowupFlat

/-!
# Helpers of `BlowupReadings.lean` (C, 3): uniform `C^{1,α}` bounds of the readings

`brc_flat_bounded_core` is the content of `flat_readings_bounded` / `flat_readings_bounded_k`
(any degree `k`), with the admissibility of the centres (`flat_centres_adm`) as a hypothesis so that
this file does not depend on `BlowupReadings.lean`. `brcRead` is `rescReadK` of `BlowupReadingsK.lean`.
Proof: (A8) at the fixed radius `r`, `brc_reading_local`, bounds of `ρ(z)/ρ(x)` from (B1'),
`dInf` bounded below by (A8)-admissibility and above by `hconv`, then `brcData_patch`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set

namespace EinsteinSmallDiameter
namespace Existence

open Models Construction

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

/-- The rescaled reading `w_δ(x)⁻¹ ρ(x)⁻ᵏ Φ^*η` of a `k`-form (same as `rescReadK`). -/
noncomputable def brcRead (D : G2Datum) (δ : ℝ) (x : D.M) (k : ℕ) (Φ : E7 → D.M)
    (η : TauCeti.RoughForm 𝓘₇ D.M ℝ k) (p : E7) : Alt k :=
  ((D.w δ x)⁻¹ * (D.ρ x)⁻¹ ^ k) • chartReading Φ η p

/-- `w_δ(z)/w_δ(x) = (ρ(z)/ρ(x))^δ`. -/
theorem brc_w_ratio (D : G2Datum) (δ : ℝ) (x z : D.M) :
    D.w δ z / D.w δ x = (D.ρ z / D.ρ x) ^ δ := by
  have hLb : 0 < D.Lb := D.gs_pos.trans (D.gs_lt.trans D.LT_lt)
  unfold G2Datum.w
  rw [← Real.div_rpow (div_pos (D.ρ_pos z) hLb).le (div_pos (D.ρ_pos x) hLb).le]
  congr 1
  have := D.ρ_pos x
  field_simp

/-- Lower bound of the (possibly capped) weight `dInf`. -/
theorem brc_dInf_ge (m : FlatModel) {p : E7} {c : ℝ} (h : c ≤ infDist p m.L) (hc : c ≤ 1) :
    c ≤ m.dInf p := by
  unfold FlatModel.dInf
  cases hcap : m.cap with
  | none => exact h
  | some d => exact le_min h (hc.trans (m.cap_ge d (by rw [hcap]; rfl)))

/-- `dInf ≤ dist(·, L)`. -/
theorem brc_dInf_le (m : FlatModel) (p : E7) : m.dInf p ≤ infDist p m.L := by
  unfold FlatModel.dInf
  cases hcap : m.cap with
  | none => exact le_rfl
  | some d => exact min_le_left _ _

/-- **Local `C^{1,α}` data of the rescaled readings of `k`-forms** at all points of the half balls of the centres `V n ⊆ Kb` (`Kb` compact), on balls of a fixed radius `ρ''` around each point, with one constant `X`. -/
theorem brc_flat_local_core (H : L2Hyps D α δ) {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M}
    (S : FlatSeq H i x) {k : ℕ} (η : ∀ n, TauCeti.RoughForm 𝓘₇ (D (i n)).M ℝ k)
    (hη1 : ∀ n, TauCeti.IsSmoothForm 𝓘₇ 1 (η n))
    (hηb : ∀ n, (H.G.atlas (i n)).weightedNorm 1 δ 0 (η n) ≤ 1)
    (𝓕 : Set (AffineSubspace ℝ E7))
    (hconv : TendstoLocallyUniformly (fun n (p : E7) => infDist p (S.m n).L)
      (fun p => infDist p (deletedSet 𝓕)) atTop)
    (Kb : Set E7) (hK : IsCompact Kb) (V : ℕ → Set E7) (hV : ∀ n, V n ⊆ Kb) {r : ℝ} (hr : 0 < r)
    (hadm : ∀ᶠ n in atTop, ∀ v ∈ V n, v ∈ (S.m n).Adm (S.R n) ∧ r ≤ (S.m n).rad v) :
    ∃ ρ'' X : ℝ, 0 < ρ'' ∧ ρ'' ≤ 1 ∧ 0 ≤ X ∧ ∀ᶠ n in atTop, ∀ v ∈ V n,
      ∀ p ∈ ball v ((S.m n).rad v / 2),
        BrcData α (brcRead (D (i n)) δ (x n) k (S.Ψ n v) (η n)) (ball p ρ'') X := by
  classical
  have hα1 : α ≤ 1 := H.hα1.le
  obtain ⟨K, hK0, hKs⟩ := brcSpec_exists k hα1
  set ρ'' : ℝ := min (H.models.r₂ r) 1 with hρ''
  have hρ''pos : 0 < ρ'' := lt_min (H.models.r₂_pos r hr) one_pos
  have hρ''le : ρ'' ≤ 1 := min_le_right _ _
  set CT : ℝ := max (H.models.CA r) 0 with hCT
  have hCT0 : 0 ≤ CT := le_max_right _ _
  set c1 : ℝ := min (3 * r / 2) 1 with hc1
  have hc1pos : 0 < c1 := lt_min (by positivity) one_pos
  have hc1le : c1 ≤ 1 := min_le_right _ _
  set K'' : Set E7 := cthickening (1 / 2) Kb with hK''def
  have hK'' : IsCompact K'' := hK.cthickening
  obtain ⟨M, hM⟩ := hK''.exists_bound_of_continuousOn
    (continuous_infDist_pt (deletedSet 𝓕)).continuousOn
  set M0 : ℝ := max M 0 with hM0
  have hM00 : 0 ≤ M0 := le_max_right _ _
  have hu := (tendstoLocallyUniformly_iff_forall_isCompact.1 hconv) K'' hK''
  rw [Metric.tendstoUniformlyOn_iff] at hu
  have hu1 := hu 1 one_pos
  have he := S.he.eventually (gt_mem_nhds (half_pos hc1pos))
  set X : ℝ := ((c1 / 2) ^ δ * (M0 + 2) ^ k) * (K * (1 + CT) ^ (k + 2)) with hX
  have hXnn : 0 ≤ X := by
    have : 0 ≤ (c1 / 2) ^ δ := Real.rpow_nonneg (by positivity) _
    positivity
  refine ⟨ρ'', X, hρ''pos, hρ''le, hXnn, ?_⟩
  filter_upwards [hadm, hu1, he] with n hn hun hen
  intro v hv
  obtain ⟨hvA, hvr⟩ := hn v hv
  have hradle : (S.m n).rad v ≤ 1 := min_le_left _ _
  have hradle2 : (S.m n).rad v ≤ infDist v (S.m n).L / 2 := min_le_right _ _
  have hdist2 : 2 * r ≤ infDist v (S.m n).L := by linarith [hvr.trans hradle2]
  intro p hp
  have hpd : dist p v < (S.m n).rad v / 2 := mem_ball.1 hp
  have h1 : 3 * r / 2 ≤ infDist p (S.m n).L := by
    have := Metric.infDist_le_infDist_add_dist (x := v) (y := p) (s := (S.m n).L)
    rw [dist_comm] at this
    linarith
  have h2 : infDist p (S.m n).L ≤ M0 + 1 := by
    have hpK : p ∈ K'' := Metric.mem_cthickening_of_dist_le p v (1 / 2) Kb (hV n hv)
      (by linarith)
    have h := hun p hpK
    rw [Real.dist_eq, abs_lt] at h
    have hMb := hM p hpK
    rw [Real.norm_of_nonneg infDist_nonneg] at hMb
    have : M ≤ M0 := le_max_left _ _
    linarith [h.2]
  have h3 := ((S.charts n).2.1 v hvA).2 p
    (mem_ball.2 (by linarith [hpd, hradle2, hvr, (S.m n).rad v |> fun _ => hpd]))
  have hd1 : c1 ≤ (S.m n).dInf p := brc_dInf_ge _ ((min_le_left _ _).trans h1) hc1le
  have hd2 : (S.m n).dInf p ≤ M0 + 1 := (brc_dInf_le _ _).trans h2
  set z := S.Ψ n v p with hz
  set t := (D (i n)).ρ z / (D (i n)).ρ (x n) with ht
  rw [abs_le] at h3
  have ht1 : c1 / 2 ≤ t := by linarith [h3.1, hen]
  have ht2 : t ≤ M0 + 2 := by linarith [h3.2, hen]
  obtain ⟨τ, -, hτ, hτN, hτ2⟩ := S.atlas n r hr v hvA hvr p hp
  have hsub : ball p ρ'' ⊆ ball p (H.models.r₂ r) := ball_subset_ball (min_le_left _ _)
  have key := brc_reading_local (H.G.atlas (i n)) hKs hK0 (x n) (hη1 n) (hηb n) hρ''le hCT0
    (hτ2.mono hsub)
    ((holderENormOn_mono 2 α hsub τ).trans
      (hτN.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))) (z := z)
    (fun q hq => hτ q (hsub hq))
  refine brcData_mono ?_ key
  rw [brc_w_ratio]
  have hpos : 0 < c1 / 2 := by positivity
  have e1 : t ^ δ ≤ (c1 / 2) ^ δ :=
    Real.rpow_le_rpow_of_nonpos hpos ht1 H.hδ0.le
  have e2 : t ^ k ≤ (M0 + 2) ^ k := pow_le_pow_left₀ (hpos.le.trans ht1) ht2 k
  have e3 : 0 ≤ K * (1 + CT) ^ (k + 2) := by positivity
  have e4 : 0 ≤ t ^ δ := Real.rpow_nonneg (hpos.le.trans ht1) _
  have e5 : 0 ≤ (c1 / 2) ^ δ := Real.rpow_nonneg hpos.le _
  have e6 : 0 ≤ t ^ k := pow_nonneg (hpos.le.trans ht1) k
  calc t ^ δ * t ^ k * (K * (1 + CT) ^ (k + 2)) ≤ ((c1 / 2) ^ δ * (M0 + 2) ^ k) *
        (K * (1 + CT) ^ (k + 2)) := by
        gcongr
    _ = X := rfl


/-- **Uniform `C^{1,α}` bounds of the rescaled readings of `k`-forms** (core of `flat_readings_bounded`). -/
theorem brc_flat_bounded_core (H : L2Hyps D α δ) {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M}
    (S : FlatSeq H i x) {k : ℕ} (η : ∀ n, TauCeti.RoughForm 𝓘₇ (D (i n)).M ℝ k)
    (hη1 : ∀ n, TauCeti.IsSmoothForm 𝓘₇ 1 (η n))
    (hηb : ∀ n, (H.G.atlas (i n)).weightedNorm 1 δ 0 (η n) ≤ 1)
    (𝓕 : Set (AffineSubspace ℝ E7))
    (hconv : TendstoLocallyUniformly (fun n (p : E7) => infDist p (S.m n).L)
      (fun p => infDist p (deletedSet 𝓕)) atTop)
    (Kc : Set E7) (hK : IsCompact Kc) {r : ℝ} (hr : 0 < r)
    (hadm : ∀ᶠ n in atTop, ∀ v ∈ Kc, v ∈ (S.m n).Adm (S.R n) ∧ r ≤ (S.m n).rad v) :
    ∃ C : ℝ≥0, ∀ᶠ n in atTop, ∀ v ∈ Kc,
      (∀ p ∈ ball v ((S.m n).rad v / 2),
        ‖brcRead (D (i n)) δ (x n) k (S.Ψ n v) (η n) p‖ ≤ C ∧
        ‖fderiv ℝ (brcRead (D (i n)) δ (x n) k (S.Ψ n v) (η n)) p‖ ≤ C) ∧
      HolderOnWith C α (fderiv ℝ (brcRead (D (i n)) δ (x n) k (S.Ψ n v) (η n)))
        (ball v ((S.m n).rad v / 2)) := by
  obtain ⟨ρ'', X, hρ, -, hX, hev⟩ := brc_flat_local_core H S η hη1 hηb 𝓕 hconv Kc hK (fun _ => Kc)
    (fun _ => subset_rfl) hr hadm
  refine ⟨(X + 2 * X * ρ'' ^ (-(α : ℝ))).toNNReal, ?_⟩
  filter_upwards [hev] with n hn v hv
  exact brcData_patch hρ hX (hn v hv)

end Existence
end EinsteinSmallDiameter
