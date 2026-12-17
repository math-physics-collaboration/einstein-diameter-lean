import EinsteinSmallDiameter.Existence.BlowupDeleted
import EinsteinSmallDiameter.Existence.PackageSpaces
import EinsteinSmallDiameter.Existence.BlowupFlatAuxA1
import EinsteinSmallDiameter.Existence.BlowupFlatAuxD1

/-!
# The lemma on passing to the limit, flat case: the steps

Notation: a flat blow-up sequence `S : FlatSeq H i x` and forms `F : ContraForms H i x`; the rescaled
readings `rescRead (D (i n)) δ (x n) (S.Ψ n v) (F.η n) = w_δ(x_n)⁻¹ ρ(x_n)⁻³ (Ψ_n v)^* η_n`;
`FlatReadConv` = their convergence to a limit `u`, in `C¹`, uniformly over all admissible centres, on
compact subsets of `ℝ⁷ ∖ L`.

Lemmas: `flat_readings_limit`, `flat_limit_equation`, `flat_limit_props`, `flat_limit_invariant`,
`flat_kernel_projection`, `DeletedFamily.isClosed`, `alt3_eq_of_coef`, `inner3φ_definite_span`.
Proved: `FlatSeq.comp`, `FlatReadConv.comp`, `w_inv_le_one`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set

namespace EinsteinSmallDiameter
namespace Existence

open Models Construction

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

/-- Restriction of a flat blow-up sequence to a subsequence. -/
def FlatSeq.comp {H : L2Hyps D α δ} {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M} (S : FlatSeq H i x)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) : FlatSeq H (i ∘ φ) (fun n => x (φ n)) where
  m n := S.m (φ n)
  Ψ n := S.Ψ (φ n)
  R n := S.R (φ n)
  e n := S.e (φ n)
  hR := S.hR.comp hφ.tendsto_atTop
  he := S.he.comp hφ.tendsto_atTop
  N := S.N
  Dm := S.Dm
  Cu := S.Cu
  charts n := S.charts (φ n)
  compat n := S.compat (φ n)
  atlas n := S.atlas (φ n)
  good n := S.good (φ n)
  capType := S.capType.imp (fun h n => h (φ n)) (fun h n => h (φ n))

/-- The rescaled reading `w_δ(x)⁻¹ ρ(x)⁻³ Φ^*η` of a 3-form in a map `Φ : ℝ⁷ → M`. -/
noncomputable def rescRead (D : G2Datum) (δ : ℝ) (x : D.M) (Φ : E7 → D.M)
    (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (p : E7) : Alt 3 :=
  ((D.w δ x)⁻¹ * (D.ρ x)⁻¹ ^ 3) • chartReading Φ η p

/-- **Convergence of the rescaled readings** along `φs` to a limit `u`, in `C¹`, uniformly over all
admissible centres, on every compact subset of `ℝ⁷ ∖ L`. -/
def FlatReadConv {H : L2Hyps D α δ} {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M} (S : FlatSeq H i x)
    (F : ContraForms H i x) (φs : ℕ → ℕ) (L : Set E7) (u : TauCeti.RoughForm 𝓘₇ E7 ℝ 3) : Prop :=
  ∀ Kc : Set E7, IsCompact Kc → Kc ⊆ Lᶜ → ∀ e > 0, ∀ᶠ n in atTop,
    ∀ v ∈ (S.m (φs n)).Adm (S.R (φs n)), ∀ p ∈ ball v ((S.m (φs n)).rad v / 2) ∩ Kc,
      ‖rescRead (D (i (φs n))) δ (x (φs n)) (S.Ψ (φs n) v) (F.η (φs n)) p - atPoint u p‖ ≤ e ∧
      ‖fderiv ℝ (rescRead (D (i (φs n))) δ (x (φs n)) (S.Ψ (φs n) v) (F.η (φs n))) p -
        fderiv ℝ (fun q => atPoint u q) p‖ ≤ e

/-- `FlatReadConv` passes to subsequences. -/
theorem FlatReadConv.comp {H : L2Hyps D α δ} {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M}
    {S : FlatSeq H i x} {F : ContraForms H i x} {φs : ℕ → ℕ} {L : Set E7}
    {u : TauCeti.RoughForm 𝓘₇ E7 ℝ 3} (h : FlatReadConv S F φs L u) {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ) : FlatReadConv S F (φs ∘ ψ) L u := fun Kc hK hKL e he =>
  hψ.tendsto_atTop.eventually (h Kc hK hKL e he)

/-- `w_δ(x)⁻¹ ≤ 1` for `δ ≤ 0`, because `ρ ≤ L_b`. -/
theorem w_inv_le_one (D : G2Datum) {δ : ℝ} (hδ : δ ≤ 0) (x : D.M) : (D.w δ x)⁻¹ ≤ 1 := by
  rw [ScaleAtlas.w_inv_eq]
  have hLb : 0 < D.Lb := D.gs_pos.trans (D.gs_lt.trans D.LT_lt)
  exact Real.rpow_le_one (div_pos (D.ρ_pos x) hLb).le
    ((div_le_one hLb).2 (D.ρ_le_Lb x)) (by linarith)

/-- **Lemma (closedness of the deleted set).** The union of a `DeletedFamily` is closed.
Proof: every point has the neighbourhood `ball x 1`, met by finitely many members, so the family of
closed sets `{(P : Set E7) | P ∈ 𝓕}` is locally finite (`LocallyFinite`); `LocallyFinite.isClosed_biUnion`
(or `isClosed_iUnion`) with `AffineSubspace.closed_of_finiteDimensional`. -/
theorem DeletedFamily.isClosed {𝓕 : Set (AffineSubspace ℝ E7)} {N : ℕ} (h : DeletedFamily 𝓕 N) :
    IsClosed (deletedSet 𝓕) := by
  have hlf : LocallyFinite (fun P : 𝓕 => ((P : AffineSubspace ℝ E7) : Set E7)) := by
    intro x
    refine ⟨ball x 1, ball_mem_nhds x one_pos, ?_⟩
    have := (h.2 x).1
    refine (this.preimage (f := fun P : 𝓕 => (P : AffineSubspace ℝ E7))
      Subtype.val_injective.injOn).subset ?_
    intro P hP
    exact ⟨P.2, hP⟩
  have hc : ∀ P : 𝓕, IsClosed (((P : AffineSubspace ℝ E7) : Set E7)) := fun P => by
    have : FiniteDimensional ℝ (P : AffineSubspace ℝ E7).direction := inferInstance
    exact AffineSubspace.isClosed_of_finiteDimensional _
  have := hlf.isClosed_iUnion hc
  convert this using 1
  ext y; simp [deletedSet]

/-- **Lemma (base point).** Eventually the deleted set of `m_n` is nonempty and
`dist(0, L_n) ≤ max(Dm, 2)`. Proof: (B2') of `S.charts n`: `0 ∈ Adm (R n)`, so `1/R_n ≤ infDist 0 L_n`
(nonempty because `infDist 0 ∅ = 0` and `R_n > 0` eventually) and `rad 0 > 0`; (B1') at `v = p = 0` with
`Ψ_n 0 0 = x_n`: `|1 − dInf_n(0)| ≤ e_n ≤ 1` eventually. Uncapped: `dInf = infDist`, so `≤ 2`;
capped: `infDist ≤ Dm` (`S.good`). -/
theorem flat_base_dist (H : L2Hyps D α δ) {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M}
    (S : FlatSeq H i x) :
    ∀ᶠ n in atTop, (S.m n).L.Nonempty ∧ infDist (0 : E7) (S.m n).L ≤ max S.Dm 2 := by
  filter_upwards [S.hR.eventually_gt_atTop 0, S.he.eventually (ge_mem_nhds (show (0:ℝ) < 1 by norm_num))]
    with n hR he
  obtain ⟨-, h2, ⟨h0, h00⟩, -⟩ := S.charts n
  have hinf : 1 / S.R n ≤ infDist (0 : E7) (S.m n).L := h0.2
  have hne : (S.m n).L.Nonempty := by
    by_contra hE
    rw [Set.not_nonempty_iff_eq_empty] at hE
    rw [hE, Metric.infDist_empty] at hinf
    have : 0 < 1 / S.R n := by positivity
    linarith
  refine ⟨hne, ?_⟩
  have hrad : 0 < (S.m n).rad 0 := by
    unfold FlatModel.rad
    have : 0 < 1 / S.R n := by positivity
    exact lt_min one_pos (by linarith)
  have hb := (h2 0 h0).2 0 (Metric.mem_ball_self hrad)
  rw [h00, div_self ((D (i n)).ρ_pos (x n)).ne'] at hb
  rw [abs_le] at hb
  have hd : (S.m n).dInf 0 ≤ 2 := by linarith [hb.1]
  cases hc : (S.m n).cap with
  | none =>
    simp only [FlatModel.dInf, hc] at hd
    exact hd.trans (le_max_right _ _)
  | some d =>
    have := (S.good n).2.1 d hc
    exact (this.2.1 0).trans (le_max_left _ _)

/-- `incTriples` has 35 entries (finite check). -/
theorem bfA_incTriples_length : incTriples.length = 35 := by decide

/-- Every strictly increasing triple occurs in `incTriples` (finite check, 343 cases). -/
theorem bfA_mem_incTriples :
    ∀ a b c : Fin 7, a < b → b < c → (![a, b, c] : Fin 3 → Fin 7) ∈ incTriples := by
  decide

/-- **Lemma (coefficients determine a 3-form).** A 3-form on `ℝ⁷` is determined by its values on the 35
increasing basis triples `incTriple n`. Proof: `Basis.ext_alternating` (or `AlternatingMap` ext on the
standard basis `E7.e`): it suffices to compare on injective tuples `Fin 3 → Fin 7`; each is a
permutation of an increasing one (sort it), and both sides change by the same sign
(`AlternatingMap.map_perm`); that `incTriples` lists exactly the increasing triples is a finite check
(`decide` over `Fin 7`³, 343 cases). -/
theorem alt3_eq_of_coef {f g : Alt 3}
    (h : ∀ n : Fin 35, f (fun r => E7.e (incTriple n r)) = g (fun r => E7.e (incTriple n r))) :
    f = g := by
  refine G2.ext_increasing f g (fun J hJ => ?_)
  have hJ' : J = ![J 0, J 1, J 2] := by funext k; fin_cases k <;> rfl
  have hmem := bfA_mem_incTriples (J 0) (J 1) (J 2) (hJ (by decide)) (hJ (by decide))
  rw [← hJ'] at hmem
  obtain ⟨k, hk, hkJ⟩ := List.mem_iff_getElem.1 hmem
  have hk35 : k < 35 := bfA_incTriples_length ▸ hk
  have := h ⟨k, hk35⟩
  have e : incTriple ⟨k, hk35⟩ = J := by
    simp only [incTriple, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, hkJ]
  rw [e] at this
  exact this

theorem bfA_center (H : L2Hyps D α δ) {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M} (S : FlatSeq H i x)
    {φs : ℕ → ℕ} (hφs : StrictMono φs) {L : Set E7}
    (hdist : TendstoLocallyUniformly (fun n (p : E7) => infDist p (S.m (φs n)).L)
      (fun p => infDist p L) atTop) {p : E7} (hp : 0 < infDist p L) :
    ∀ᶠ n in atTop, p ∈ (S.m (φs n)).Adm (S.R (φs n)) ∧ 0 < (S.m (φs n)).rad p ∧
      ‖((D (i (φs n))).ρ (x (φs n)))⁻¹ ^ 3 •
          chartReading (S.Ψ (φs n) p) (D (i (φs n))).φ p - stdPhi‖ ≤ |S.e (φs n)| ∧
      |(D (i (φs n))).ρ (S.Ψ (φs n) p p) / (D (i (φs n))).ρ (x (φs n)) -
          (S.m (φs n)).dInf p| ≤ S.e (φs n) := by
  have hd := bfA_tendsto_at hdist p
  have hR := S.hR.comp hφs.tendsto_atTop
  have hd2 : 0 < infDist p L / 2 := by positivity
  filter_upwards [hd.eventually (lt_mem_nhds (half_lt_self hp)),
    hR.eventually_ge_atTop (max ‖p‖ (2 / infDist p L))] with n hn hRn
  have hRpos : 0 < S.R (φs n) :=
    lt_of_lt_of_le (by positivity) ((le_max_right _ _).trans hRn)
  have hnorm : ‖p‖ ≤ S.R (φs n) := (le_max_left _ _).trans hRn
  have h1R : 1 / S.R (φs n) ≤ infDist p (S.m (φs n)).L := by
    have : 1 / S.R (φs n) ≤ infDist p L / 2 := by
      rw [div_le_iff₀ hRpos]
      have h2 : 2 / infDist p L ≤ S.R (φs n) := (le_max_right _ _).trans hRn
      rw [div_le_iff₀ hp] at h2
      linarith
    linarith
  have hadm : p ∈ (S.m (φs n)).Adm (S.R (φs n)) := ⟨hnorm, h1R⟩
  have hrad : 0 < (S.m (φs n)).rad p := by
    unfold FlatModel.rad
    exact lt_min one_pos (by linarith)
  obtain ⟨-, h2, -, -, -, -⟩ := S.charts (φs n)
  have hb := h2 p hadm
  refine ⟨hadm, hrad, ?_, hb.2 p (mem_ball_self hrad)⟩
  have h3 := le_trans (bfA_ofReal_norm_le_holder' (α := α) (mem_ball_self hrad)
    (fun q => ((D (i (φs n))).ρ (x (φs n)))⁻¹ ^ 3 •
          chartReading (S.Ψ (φs n) p) (D (i (φs n))).φ q - stdPhi)) hb.1
  rcases (ENNReal.ofReal_le_ofReal_iff').1 h3 with h | h
  · exact h.trans (le_abs_self _)
  · exact h.trans (abs_nonneg _)

theorem bfA_limit (H : L2Hyps D α δ) {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M} (S : FlatSeq H i x)
    (F : ContraForms H i x) {φs : ℕ → ℕ} (hφs : StrictMono φs) {L : Set E7}
    {u : TauCeti.RoughForm 𝓘₇ E7 ℝ 3} (hconv : FlatReadConv S F φs L u)
    (hdist : TendstoLocallyUniformly (fun n (p : E7) => infDist p (S.m (φs n)).L)
      (fun p => infDist p L) atTop) {p : E7} (hp : 0 < infDist p L) :
    Tendsto (fun n => ((D (i (φs n))).w δ (x (φs n)))⁻¹ *
      formNorm ((D (i (φs n))).φ (S.Ψ (φs n) p p)) (F.η (φs n) (S.Ψ (φs n) p p))) atTop
      (𝓝 (formNorm stdPhi (atPoint u p))) := by
  have hc := bfA_center H S hφs hdist hp
  have hpL : p ∈ Lᶜ := by
    intro hpm
    rw [Metric.infDist_zero_of_mem hpm] at hp
    exact lt_irrefl _ hp
  set g1 : ℕ → Alt 3 := fun n => ((D (i (φs n))).ρ (x (φs n)))⁻¹ ^ 3 •
    chartReading (S.Ψ (φs n) p) (D (i (φs n))).φ p with hg1def
  set g2 : ℕ → Alt 3 := fun n => rescRead (D (i (φs n))) δ (x (φs n)) (S.Ψ (φs n) p)
    (F.η (φs n)) p with hg2def
  have he := (S.he.comp hφs.tendsto_atTop).abs
  have hg1 : Tendsto g1 atTop (𝓝 stdPhi) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ (by simpa using he)
    filter_upwards [hc] with n hn using hn.2.2.1
  have hg2 : Tendsto g2 atTop (𝓝 (atPoint u p)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hc, hconv {p} isCompact_singleton (by simpa using hpL) (ε / 2)
      (half_pos hε)] with n hn hn2
    have := (hn2 p hn.1 p ⟨mem_ball_self (half_pos hn.2.1), Set.mem_singleton p⟩).1
    rw [dist_eq_norm]; linarith
  obtain ⟨δ', hδ', hposB⟩ := Assembly.exists_frame_bound
  have hpos : ∀ᶠ n in atTop, IsPositive (g1 n) := by
    filter_upwards [hg1.eventually (Metric.closedBall_mem_nhds stdPhi hδ')] with n hn
    have h1 : g1 n = stdPhi + (g1 n - stdPhi) := by abel
    rw [h1]
    refine (hposB _ ?_).1
    simpa [Metric.mem_closedBall, dist_eq_norm] using hn
  have hcont := (bfA_continuousOn_formNorm (k := 3)) (stdPhi, atPoint u p, atPoint u p)
    Assembly.isPositive_stdPhi
  have hT : Tendsto (fun n => (g1 n, g2 n, g2 n)) atTop
      (𝓝[{q : Alt 3 × Alt 3 × Alt 3 | IsPositive q.1}] (stdPhi, atPoint u p, atPoint u p)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hg1.prodMk_nhds (hg2.prodMk_nhds hg2), hpos⟩
  have hlim := hcont.tendsto.comp hT
  refine hlim.congr' ?_
  filter_upwards [hc, hpos] with n hn hpn
  simp only [Function.comp]
  have hs := (D (i (φs n))).ρ_pos (x (φs n))
  have hW : 0 < ((D (i (φs n))).w δ (x (φs n)))⁻¹ := inv_pos.2 (bfA_w_pos _ _ _)
  have := bfA_reading_formNorm (D (i (φs n))) (S.Ψ (φs n) p) p
    (W := ((D (i (φs n))).w δ (x (φs n)))⁻¹) hs (F.η (φs n)) hpn
  rw [abs_of_pos hW] at this
  exact this

theorem bfA_bound (H : L2Hyps D α δ) {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M} (S : FlatSeq H i x)
    (F : ContraForms H i x) {φs : ℕ → ℕ} (hφs : StrictMono φs) {L : Set E7}
    {u : TauCeti.RoughForm 𝓘₇ E7 ℝ 3} (hconv : FlatReadConv S F φs L u)
    (hdist : TendstoLocallyUniformly (fun n (p : E7) => infDist p (S.m (φs n)).L)
      (fun p => infDist p L) atTop) {p : E7} (hp : 0 < infDist p L) {θ : ℝ} (hθ : 0 < θ)
    (hr : ∀ᶠ n in atTop, θ ≤ (D (i (φs n))).ρ (S.Ψ (φs n) p p) /
      (D (i (φs n))).ρ (x (φs n))) :
    formNorm stdPhi (atPoint u p) ≤ H.G.C₀ ^ (((3 : ℕ) : ℝ) / 2) * θ ^ δ := by
  refine le_of_tendsto (bfA_limit H S F hφs hconv hdist hp) ?_
  filter_upwards [hr] with n hn
  have h1 := bfA_sup_bound (H.G.atlas (i (φs n))) H.G.c₀_pos δ (F.η (φs n)) (F.bound (φs n))
    (S.Ψ (φs n) p p)
  have hC := ((H.G.atlas (i (φs n))).C₀_pos H.G.c₀_pos (x (φs n))).le
  have hW := inv_pos.2 (bfA_w_pos (D (i (φs n))) δ (x (φs n)))
  calc ((D (i (φs n))).w δ (x (φs n)))⁻¹ *
        formNorm ((D (i (φs n))).φ (S.Ψ (φs n) p p)) (F.η (φs n) (S.Ψ (φs n) p p))
      ≤ ((D (i (φs n))).w δ (x (φs n)))⁻¹ * (H.G.C₀ ^ (((3 : ℕ) : ℝ) / 2) *
          (D (i (φs n))).w δ (S.Ψ (φs n) p p)) := mul_le_mul_of_nonneg_left h1 hW.le
    _ = H.G.C₀ ^ (((3 : ℕ) : ℝ) / 2) * (((D (i (φs n))).w δ (x (φs n)))⁻¹ *
          (D (i (φs n))).w δ (S.Ψ (φs n) p p)) := by ring
    _ = H.G.C₀ ^ (((3 : ℕ) : ℝ) / 2) * ((D (i (φs n))).ρ (S.Ψ (φs n) p p) /
          (D (i (φs n))).ρ (x (φs n))) ^ δ := by rw [bfA_w_ratio]
    _ ≤ H.G.C₀ ^ (((3 : ℕ) : ℝ) / 2) * θ ^ δ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hθ hn H.hδ0.le)
          (Real.rpow_nonneg hC _)

/-- **Lemma (weight bound and non-vanishing).** Under `FlatReadConv` and the convergence
of the deleted sets: `0 ∉ L`, `coefOf u 0 ≠ 0`, and `‖coefOf u p‖ ≤ C dist(p, L)^δ` off `L`.
Proof plan. Base point: `S.charts` (B2') `0 ∈ Adm`, `Ψ_n 0 0 = x_n`, and (B1') at `p = 0`:
`|1 − dInf_n(0)| ≤ e_n`, so `dist(0, L_n) ≥ 1 − e_n` and `dist(0, L) ≥ 1` (`hdist`), `0 ∉ L`.
`|rescRead (Ψ 0) η (0)|_{φ_n(0)} = w(x)⁻¹|η(x)|_g ≥ F.c` (`chartReading` at `0` with `Ψ 0 0 = x`,
`formNorm` is invariant under pull-back and homogeneous under `φ ↦ s⁻³φ`); `φ_n(0) → φ₀` ((B1')) and
`formNorm` is continuous in both arguments at positive forms, so `formNorm stdPhi (u 0) ≥ F.c > 0`.
Bound: `|η(z)|_g ≤ C w(z)` (`weightedSupNorm_le_weightedNorm`, `F.bound`), so
`|rescRead (Ψ v) η (p)|_{φ_n(p)} ≤ C w(z)/w(x) = C (ρ(z)/ρ(x))^δ`, `ρ(z)/ρ(x) = dInf_n(p) ± e_n`;
in the limit `formNorm stdPhi (u p) ≤ C dInf(p)^δ` with `dInf = dist(·,L)` (uncapped) or
`min(dist(·,L), cap)` (capped, `cap_n ∈ [1, Dm]` converges along a subsequence; `dist ≤ Dm` by
`FlatGood`, so `min(dist, cap) ≥ dist/max(1, Dm)`); `‖coefOf u p‖ ≤ C' formNorm stdPhi (u p)`
(finite-dimensional norm equivalence). -/
theorem flat_limit_props (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : FlatSeq H i x) (F : ContraForms H i x) {φs : ℕ → ℕ}
    (hφs : StrictMono φs) {L : Set E7} (hL : IsClosed L) {u : TauCeti.RoughForm 𝓘₇ E7 ℝ 3}
    (hconv : FlatReadConv S F φs L u)
    (hdist : TendstoLocallyUniformly (fun n (p : E7) => infDist p (S.m (φs n)).L)
      (fun p => infDist p L) atTop) :
    (0 : E7) ∉ L ∧ coefOf u 0 ≠ 0 ∧
      ∃ C : ℝ, ∀ p ∈ Lᶜ, ‖coefOf u p‖ ≤ C * infDist p L ^ δ := by
  have hR := S.hR.comp hφs.tendsto_atTop
  have he := S.he.comp hφs.tendsto_atTop
  have hd0 := bfA_tendsto_at hdist 0
  have hge : ∀ᶠ n in atTop, 1 - S.e (φs n) ≤ infDist (0 : E7) (S.m (φs n)).L := by
    filter_upwards [hR.eventually_gt_atTop 0] with n hRn
    obtain ⟨-, h2, ⟨h0, h00⟩, -⟩ := S.charts (φs n)
    have hinf : 1 / S.R (φs n) ≤ infDist (0 : E7) (S.m (φs n)).L := h0.2
    have hrad : 0 < (S.m (φs n)).rad 0 := by
      unfold FlatModel.rad
      have : 0 < 1 / S.R (φs n) := one_div_pos.2 hRn
      exact lt_min one_pos (by linarith)
    have hb := (h2 0 h0).2 0 (mem_ball_self hrad)
    rw [h00, div_self ((D (i (φs n))).ρ_pos (x (φs n))).ne'] at hb
    have h1 : 1 - S.e (φs n) ≤ (S.m (φs n)).dInf 0 := by linarith [(abs_le.1 hb).2]
    have hdi : (S.m (φs n)).dInf 0 ≤ infDist (0 : E7) (S.m (φs n)).L := by
      unfold FlatModel.dInf
      split <;> simp
    linarith
  have h1 : 1 ≤ infDist (0 : E7) L :=
    le_of_tendsto_of_tendsto (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub he) hd0 hge
  have hLne : L.Nonempty := by
    by_contra hE
    rw [Set.not_nonempty_iff_eq_empty] at hE
    rw [hE, Metric.infDist_empty] at h1
    linarith
  have h0L : (0 : E7) ∉ L := fun h => by
    rw [Metric.infDist_zero_of_mem h] at h1
    linarith
  have hposd : ∀ p ∈ Lᶜ, 0 < infDist p L := fun p hp =>
    (hL.notMem_iff_infDist_pos hLne).1 hp
  refine ⟨h0L, ?_, ?_⟩
  · have hlim0 := bfA_limit H S F hφs hconv hdist (p := 0) (hposd 0 h0L)
    have hc : F.c ≤ formNorm stdPhi (atPoint u 0) := by
      refine ge_of_tendsto hlim0 (Eventually.of_forall fun n => ?_)
      have hx := F.hx (φs n)
      have h00 := (S.charts (φs n)).2.2.1.2
      rw [h00]
      exact hx
    intro hz
    have hu0 : atPoint u 0 = 0 := alt3_eq_of_coef (fun n => by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 35) => v n) hz
      exact this)
    rw [hu0, bfA_formNorm_std, norm_zero] at hc
    linarith [F.c_pos]
  · have hC0 : 0 < H.G.C₀ := (H.G.atlas (i 0)).C₀_pos H.G.c₀_pos (x 0)
    set K0 := H.G.C₀ ^ (((3 : ℕ) : ℝ) / 2) with hK0
    have hK0nn : 0 ≤ K0 := Real.rpow_nonneg hC0.le _
    set M : ℝ := max 1 (S.Dm ^ (-δ)) with hM
    have hM1 : 1 ≤ M := le_max_left _ _
    have h2δ : 0 < (2 : ℝ) ^ δ := Real.rpow_pos_of_pos two_pos _
    refine ⟨6 * K0 / 2 ^ δ * M, fun p hp => ?_⟩
    have hd := hposd p hp
    have hdp := bfA_tendsto_at hdist p
    have hdδ : 0 < infDist p L ^ δ := Real.rpow_pos_of_pos hd _
    have hcoef : ‖coefOf u p‖ ≤ 6 * formNorm stdPhi (atPoint u p) := by
      rw [bfA_formNorm_std]
      exact bfA_coef_le _
    suffices hfin : formNorm stdPhi (atPoint u p) ≤
        K0 * (M / 2 ^ δ) * infDist p L ^ δ by
      calc ‖coefOf u p‖ ≤ 6 * formNorm stdPhi (atPoint u p) := hcoef
        _ ≤ 6 * (K0 * (M / 2 ^ δ) * infDist p L ^ δ) := by linarith
        _ = 6 * K0 / 2 ^ δ * M * infDist p L ^ δ := by ring
    have hd34 : ∀ᶠ n in atTop, 3 * infDist p L / 4 < infDist p (S.m (φs n)).L :=
      hdp.eventually (lt_mem_nhds (by linarith))
    have hcen := bfA_center H S hφs hdist hd
    rcases S.capType with hcap | hcap
    · -- capped
      have hdle : infDist p L ≤ S.Dm := by
        refine le_of_tendsto' hdp (fun n => ?_)
        obtain ⟨dc, hdc⟩ := Option.isSome_iff_exists.1 (hcap (φs n))
        exact ((S.good (φs n)).2.1 dc (by simp [hdc])).2.1 p
      have hm : 0 < min (infDist p L) 1 := lt_min hd one_pos
      have hbd := bfA_bound H S F hφs hconv hdist hd (θ := min (infDist p L) 1 / 2)
        (by positivity) (by
          filter_upwards [hcen, hd34, he.eventually (gt_mem_nhds
            (by positivity : (0 : ℝ) < min (infDist p L) 1 / 4))] with n hn h34 hen
          obtain ⟨dc, hdc⟩ := Option.isSome_iff_exists.1 (hcap (φs n))
          have hdc1 : 1 ≤ dc := (S.m (φs n)).cap_ge dc (by simp [hdc])
          have hdI : (S.m (φs n)).dInf p =
              min (infDist p (S.m (φs n)).L) dc := by simp [FlatModel.dInf, hdc]
          have hlow : 3 / 4 * min (infDist p L) 1 ≤ (S.m (φs n)).dInf p := by
            rw [hdI]
            refine le_min ?_ ?_
            · nlinarith [min_le_left (infDist p L) 1]
            · nlinarith [min_le_right (infDist p L) 1]
          have hen' : S.e (φs n) < min (infDist p L) 1 / 4 := hen
          have := (abs_le.1 hn.2.2.2).1
          linarith)
      have hrpow : (min (infDist p L) 1 / 2) ^ δ =
          min (infDist p L) 1 ^ δ / 2 ^ δ := Real.div_rpow hm.le two_pos.le δ
      have hmδ : min (infDist p L) 1 ^ δ ≤ M * infDist p L ^ δ := by
        rcases le_total (infDist p L) 1 with h | h
        · rw [min_eq_left h]
          nlinarith
        · rw [min_eq_right h, Real.one_rpow]
          rcases eq_or_lt_of_le h with h' | h'
          · rw [← h', Real.one_rpow]; nlinarith
          · have hDm : 0 < S.Dm := lt_of_lt_of_le hd hdle
            have h3 : S.Dm ^ δ ≤ infDist p L ^ δ :=
              Real.rpow_le_rpow_of_nonpos hd hdle H.hδ0.le
            have h4 : 1 ≤ S.Dm ^ (-δ) * infDist p L ^ δ := by
              rw [Real.rpow_neg hDm.le]
              have hpos : 0 < S.Dm ^ δ := Real.rpow_pos_of_pos hDm _
              rw [inv_mul_eq_div, le_div_iff₀ hpos]
              linarith
            have h5 : S.Dm ^ (-δ) * infDist p L ^ δ ≤ M * infDist p L ^ δ :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) hdδ.le
            linarith
      calc formNorm stdPhi (atPoint u p) ≤ K0 * (min (infDist p L) 1 / 2) ^ δ := hbd
        _ = K0 * (min (infDist p L) 1 ^ δ / 2 ^ δ) := by rw [hrpow]
        _ ≤ K0 * (M * infDist p L ^ δ / 2 ^ δ) := by
            gcongr
        _ = K0 * (M / 2 ^ δ) * infDist p L ^ δ := by ring
    · -- uncapped
      have hbd := bfA_bound H S F hφs hconv hdist hd (θ := infDist p L / 2)
        (by positivity) (by
          filter_upwards [hcen, hd34, he.eventually (gt_mem_nhds
            (by positivity : (0 : ℝ) < infDist p L / 4))] with n hn h34 hen
          have hdI : (S.m (φs n)).dInf p = infDist p (S.m (φs n)).L := by
            simp [FlatModel.dInf, hcap (φs n)]
          have hen' : S.e (φs n) < infDist p L / 4 := hen
          have := (abs_le.1 hn.2.2.2).1
          rw [hdI] at this
          linarith)
      have hrpow : (infDist p L / 2) ^ δ = infDist p L ^ δ / 2 ^ δ :=
        Real.div_rpow hd.le two_pos.le δ
      calc formNorm stdPhi (atPoint u p) ≤ K0 * (infDist p L / 2) ^ δ := hbd
        _ = K0 * (1 / 2 ^ δ) * infDist p L ^ δ := by rw [hrpow]; ring
        _ ≤ K0 * (M / 2 ^ δ) * infDist p L ^ δ := by
            gcongr

/-- `pullAlt` is homogeneous (helper of `flat_limit_invariant'`). -/
theorem bfD_pullAlt_smul {k : ℕ} (B : E7 →L[ℝ] E7) (c : ℝ) (a : Alt k) :
    pullAlt B (c • a) = c • pullAlt B a := by
  unfold pullAlt
  ext v
  simp

/-- **Invariance** (with the hypothesis `hLne : L.Nonempty`, needed so that
`p ∉ L` gives `infDist p L > 0`; for `L = ∅` the admissible-centre argument has no input; the only
caller has `hne` from `deleted_set_subseq`). -/
theorem flat_limit_invariant' (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : FlatSeq H i x) (F : ContraForms H i x) {φs : ℕ → ℕ}
    (hφs : StrictMono φs) {L : Set E7} (hL : IsClosed L) (hLne : L.Nonempty)
    {u : TauCeti.RoughForm 𝓘₇ E7 ℝ 3}
    (hconv : FlatReadConv S F φs L u) (hu : ContinuousOn (fun p => atPoint u p) Lᶜ)
    (hdist : TendstoLocallyUniformly (fun n (p : E7) => infDist p (S.m (φs n)).L)
      (fun p => infDist p L) atTop)
    (A : E7 ≃ₗᵢ[ℝ] E7) (g : ℕ → AllowedMap) (hg : ∀ n, g n ∈ (S.m (φs n)).allowed)
    (hgA : ∀ n, (g n).A = A) (b : E7) (hb : Tendsto (fun n => (g n).b) atTop (𝓝 b)) :
    ∀ p ∈ Lᶜ, A p + b ∉ L ∧
      pullAlt (A.toContinuousLinearEquiv : E7 →L[ℝ] E7) (atPoint u (A p + b)) = atPoint u p := by
  intro p hp
  have hd : 0 < infDist p L := (hL.notMem_iff_infDist_pos hLne).1 hp
  have hgp : ∀ n, (g n).toFun p = A p + (g n).b := fun n => by
    unfold AllowedMap.toFun; rw [hgA n]
  have hbn : Tendsto (fun n => ‖(g n).b - b‖) atTop (𝓝 0) := by
    have := (hb.sub_const b)
    simpa using this.norm
  -- step 1
  have hq1 : infDist (A p + b) L = infDist p L := by
    have h1 := bfA_tendsto_at hdist (A p + b)
    have h2 := bfA_tendsto_at hdist p
    have h3 : Tendsto (fun n => infDist (A p + b) (S.m (φs n)).L - infDist p (S.m (φs n)).L)
        atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) hbn
      have e1 : infDist p (S.m (φs n)).L = infDist ((g n).toFun p) (S.m (φs n)).L :=
        (bfD_allowed_infDist _ (hg n) p).symm
      have e2 : dist (A p + b) ((g n).toFun p) = ‖(g n).b - b‖ := by
        rw [hgp n, dist_add_left, dist_eq_norm, norm_sub_rev]
      rw [e1, Real.norm_eq_abs, abs_sub_le_iff]
      constructor
      · have := infDist_le_infDist_add_dist (x := A p + b) (y := (g n).toFun p) (s := (S.m (φs n)).L)
        linarith
      · have := infDist_le_infDist_add_dist (x := (g n).toFun p) (y := A p + b) (s := (S.m (φs n)).L)
        rw [dist_comm] at this
        linarith
    have := tendsto_nhds_unique (h1.sub h2) h3
    linarith
  have hqL : A p + b ∉ L := fun h => by
    rw [Metric.infDist_zero_of_mem h] at hq1
    linarith
  refine ⟨hqL, ?_⟩
  set d := infDist p L with hd_def
  set q := A p + b with hq_def
  set Acl : E7 →L[ℝ] E7 := (A.toContinuousLinearEquiv : E7 →L[ℝ] E7) with hAcl
  have hc := bfA_center H S hφs hdist hd
  have hR := S.hR.comp hφs.tendsto_atTop
  have he0 := (S.he.comp hφs.tendsto_atTop).abs
  set r' : ℝ := min 1 (d / 4) with hr'
  have hr'pos : 0 < r' := lt_min one_pos (by positivity)
  have hcond : ∀ᶠ n in atTop, p ∈ (S.m (φs n)).Adm (S.R (φs n)) ∧
      (g n).toFun p ∈ (S.m (φs n)).Adm (S.R (φs n)) ∧ ‖(g n).toFun p - p‖ ≤ S.R (φs n) := by
    filter_upwards [hc, hR.eventually_ge_atTop (2 * ‖p‖ + ‖b‖ + 1),
      hb.norm.eventually (gt_mem_nhds (lt_add_one ‖b‖))] with n hn hRn hbn'
    change 2 * ‖p‖ + ‖b‖ + 1 ≤ S.R (φs n) at hRn
    have hAp : ‖A p‖ = ‖p‖ := A.norm_map p
    refine ⟨hn.1, ⟨?_, ?_⟩, ?_⟩
    · rw [hgp n]
      calc ‖A p + (g n).b‖ ≤ ‖A p‖ + ‖(g n).b‖ := norm_add_le _ _
        _ ≤ S.R (φs n) := by rw [hAp]; linarith [norm_nonneg p, norm_nonneg b]
    · rw [bfD_allowed_infDist _ (hg n) p]
      exact hn.1.2
    · rw [hgp n]
      calc ‖A p + (g n).b - p‖ ≤ ‖A p‖ + ‖(g n).b‖ + ‖p‖ := by
            calc ‖A p + (g n).b - p‖ ≤ ‖A p + (g n).b‖ + ‖p‖ := norm_sub_le _ _
              _ ≤ ‖A p‖ + ‖(g n).b‖ + ‖p‖ := by gcongr; exact norm_add_le _ _
        _ ≤ S.R (φs n) := by rw [hAp]; linarith [norm_nonneg p, norm_nonneg b]
  have hτ : ∀ n, ∃ τ : E7 → E7, (p ∈ (S.m (φs n)).Adm (S.R (φs n)) ∧
      (g n).toFun p ∈ (S.m (φs n)).Adm (S.R (φs n)) ∧ ‖(g n).toFun p - p‖ ≤ S.R (φs n)) →
      ((∀ p' ∈ ball p ((S.m (φs n)).rad p / 2),
          S.Ψ (φs n) ((g n).toFun p) (τ p') = S.Ψ (φs n) p p') ∧
        holderENormOn 2 0 (ball p ((S.m (φs n)).rad p / 2)) (fun p' => τ p' - (g n).toFun p') ≤
          ENNReal.ofReal (S.e (φs n)) ∧
        ContDiffOn ℝ 2 τ (ball p ((S.m (φs n)).rad p / 2))) := by
    intro n
    by_cases hcn : p ∈ (S.m (φs n)).Adm (S.R (φs n)) ∧
      (g n).toFun p ∈ (S.m (φs n)).Adm (S.R (φs n)) ∧ ‖(g n).toFun p - p‖ ≤ S.R (φs n)
    · obtain ⟨-, -, -, -, h5, -⟩ := S.charts (φs n)
      obtain ⟨τ, h1, h2, h3⟩ := h5 p hcn.1 (g n) (hg n) hcn.2.1 hcn.2.2
      exact ⟨τ, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨id, fun h => absurd h hcn⟩
  choose τ hτ using hτ
  have hbd : ∀ᶠ n in atTop, ‖τ n p - (g n).toFun p‖ ≤ |S.e (φs n)| ∧
      ‖fderiv ℝ (τ n) p - Acl‖ ≤ |S.e (φs n)| := by
    filter_upwards [hcond, hc] with n hn hcn
    obtain ⟨h1, h2, h3⟩ := hτ n hn
    have := bfD_trans_bound (mem_ball_self (half_pos hcn.2.1)) isOpen_ball h3 h2
    rw [hgA n] at this
    exact this
  have hw : Tendsto (fun n => (g n).toFun p) atTop (𝓝 q) := by
    have : (fun n => (g n).toFun p) = fun n => A p + (g n).b := funext hgp
    rw [this]
    exact tendsto_const_nhds.add hb
  have ht : Tendsto (fun n => τ n p) atTop (𝓝 q) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun n => |S.e (φs n)| + ‖(g n).toFun p - q‖) atTop (𝓝 0) := by
      have := he0.add (tendsto_iff_norm_sub_tendsto_zero.1 hw)
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ h0
    filter_upwards [hbd] with n hn
    calc ‖τ n p - q‖ ≤ ‖τ n p - (g n).toFun p‖ + ‖(g n).toFun p - q‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by gcongr; exact hn.1
  have hD : Tendsto (fun n => fderiv ℝ (τ n) p) atTop (𝓝 Acl) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ (by simpa using he0)
    filter_upwards [hbd] with n hn using hn.2
  -- the identity of readings
  have hid : ∀ᶠ n in atTop,
      rescRead (D (i (φs n))) δ (x (φs n)) (S.Ψ (φs n) p) (F.η (φs n)) p =
        pullAlt (fderiv ℝ (τ n) p) (rescRead (D (i (φs n))) δ (x (φs n))
          (S.Ψ (φs n) ((g n).toFun p)) (F.η (φs n)) (τ n p)) := by
    filter_upwards [hcond, hc] with n hn hcn
    obtain ⟨h1, h2, h3⟩ := hτ n hn
    unfold rescRead
    rw [bfD_chart_comp (((S.charts (φs n)).1 _)) isOpen_ball (mem_ball_self (half_pos hcn.2.1)) h3 h1,
      bfD_pullAlt_smul]
  -- limit of the left side
  have hpL : p ∈ Lᶜ := hp
  have hL1 : Tendsto (fun n => rescRead (D (i (φs n))) δ (x (φs n)) (S.Ψ (φs n) p) (F.η (φs n)) p)
      atTop (𝓝 (atPoint u p)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hc, hconv {p} isCompact_singleton (by simpa using hpL) (ε / 2)
      (half_pos hε)] with n hn hn2
    have := (hn2 p hn.1 p ⟨mem_ball_self (half_pos hn.2.1), Set.mem_singleton p⟩).1
    rw [dist_eq_norm]; linarith
  -- limit of the right side
  have hKL : closedBall q (d / 2) ⊆ Lᶜ := by
    intro y hy hyL
    have := infDist_le_dist_of_mem (x := q) hyL
    rw [hq1] at this
    have hy' := mem_closedBall.1 hy
    rw [dist_comm] at hy'
    linarith
  have hdn : ∀ᶠ n in atTop, d / 2 < infDist p (S.m (φs n)).L :=
    (bfA_tendsto_at hdist p).eventually (lt_mem_nhds (half_lt_self hd))
  have hcont : ContinuousAt (fun z => atPoint u z) q := hu.continuousAt (hL.isOpen_compl.mem_nhds hqL)
  have hcont' : Tendsto (fun n => atPoint u (τ n p)) atTop (𝓝 (atPoint u q)) :=
    hcont.tendsto.comp ht
  have ha : Tendsto (fun n => rescRead (D (i (φs n))) δ (x (φs n))
      (S.Ψ (φs n) ((g n).toFun p)) (F.η (φs n)) (τ n p)) atTop (𝓝 (atPoint u q)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hcond, hbd, hdn, he0.eventually (gt_mem_nhds (half_pos hr'pos)),
      ht.eventually (closedBall_mem_nhds q (half_pos hd)),
      hconv (closedBall q (d / 2)) (isCompact_closedBall _ _) hKL (ε / 2) (half_pos hε),
      (Metric.tendsto_nhds.1 hcont') (ε / 2) (half_pos hε)] with n hn hbn hdn' hen htn hn2 hcn
    have hrad : (S.m (φs n)).rad ((g n).toFun p) = (S.m (φs n)).rad p := by
      unfold FlatModel.rad; rw [bfD_allowed_infDist _ (hg n) p]
    have hrad' : r' ≤ (S.m (φs n)).rad p := by
      unfold FlatModel.rad
      refine le_min (min_le_left _ _) ?_
      exact (min_le_right _ _).trans (by linarith)
    have hmem : τ n p ∈ ball ((g n).toFun p) ((S.m (φs n)).rad ((g n).toFun p) / 2) := by
      have hen' : |S.e (φs n)| < r' / 2 := hen
      rw [mem_ball, dist_eq_norm, hrad]
      linarith [hbn.1]
    have := (hn2 ((g n).toFun p) hn.2.1 (τ n p) ⟨hmem, htn⟩).1
    rw [dist_eq_norm]
    rw [dist_eq_norm] at hcn
    calc _ ≤ ‖_ - atPoint u (τ n p)‖ + ‖atPoint u (τ n p) - atPoint u q‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε := by linarith
  have hR1 := bfD_pullAlt_tendsto hD ha
  exact (tendsto_nhds_unique (hR1.congr' (hid.mono fun n h => h.symm)) hL1)

/-- `⟨η, η⟩₃ = 0` forces `η = 0` (sum of squares of the coefficients). -/
theorem bfA_altInner3_self_eq_zero {η : Alt 3} (h : altInner3 η η = 0) : η = 0 := by
  have h6 : ∑ i, ∑ j, ∑ k, η ![E7.e i, E7.e j, E7.e k] * η ![E7.e i, E7.e j, E7.e k] = 0 := by
    unfold altInner3 at h
    rcases mul_eq_zero.1 h with h | h
    · norm_num at h
    · exact h
  have hnn : ∀ i j k, 0 ≤ η ![E7.e i, E7.e j, E7.e k] * η ![E7.e i, E7.e j, E7.e k] :=
    fun i j k => mul_self_nonneg _
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun k _ => hnn i j k)).1 h6
  refine G2.ext_increasing η 0 (fun J hJ => ?_)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Finset.sum_nonneg fun k _ => hnn (J 0) j k)).1
    (h1 (J 0) (Finset.mem_univ _))
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hnn (J 0) (J 1) k)).1
    (h2 (J 1) (Finset.mem_univ _))
  have h4 := h3 (J 2) (Finset.mem_univ _)
  have hf : (fun i => E7.e (J i)) = ![E7.e (J 0), E7.e (J 1), E7.e (J 2)] := by
    funext k; fin_cases k <;> rfl
  rw [hf]
  simpa using h4

/-- `inner3φ` is linear in the second argument over finite sums. -/
theorem bfA_inner3φ_sum_right (w c : Alt 3) (kb : Fin 7 → Alt 3) (β : Fin 7 → ℝ) :
    inner3φ w c (∑ a, β a • kb a) = ∑ a, β a * inner3φ w c (kb a) := by
  classical
  have : ∀ s : Finset (Fin 7), inner3φ w c (∑ a ∈ s, β a • kb a) = ∑ a ∈ s, β a * inner3φ w c (kb a) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have := csn_inner3φ_smul_right w c 0 0
      simpa using this
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, slv_inner3φ_add, ih, csn_inner3φ_smul_right]
  exact this _

/-- **Lemma (definiteness of `inner3φ` on a span).** If `c = ∑ β_a kb_a` and `⟨c, kb_a⟩_w = 0` for all `a`
(`w` positive), then `c = 0`. Proof: `inner3φ w` is bilinear (`pullAlt` linear, `altInner3` a finite sum of
products), so `⟨c, c⟩_w = ∑ β_a ⟨c, kb_a⟩_w = 0`; `altInner3 η η = (1/6)∑ η(eᵢ,eⱼ,e_k)² = 0` forces
`η = 0` on all basis triples, hence `η = 0` (multilinearity); `pullAlt` by the invertible
`(frame w).symm` is injective. -/
theorem inner3φ_definite_span (w : Alt 3) (kb : Fin 7 → Alt 3) (β : Fin 7 → ℝ) (c : Alt 3)
    (hc : c = ∑ a, β a • kb a) (h : ∀ a, inner3φ w c (kb a) = 0) : c = 0 := by
  have h0 : inner3φ w c c = 0 := by
    have h' : inner3φ w c (∑ a, β a • kb a) = 0 := by
      rw [bfA_inner3φ_sum_right]
      simp [h]
    rwa [← hc] at h'
  have h1 : altInner3 (pullAlt (((frame w).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) c)
      (pullAlt (((frame w).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) c) = 0 := h0
  have h2 := bfA_altInner3_self_eq_zero h1
  have h3 : pullAlt (((frame w) : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
      (pullAlt (((frame w).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) c) = c := by
    ext v
    simp [pullAlt]
  rw [← h3, h2]
  ext v
  simp [pullAlt]

end Existence
end EinsteinSmallDiameter
