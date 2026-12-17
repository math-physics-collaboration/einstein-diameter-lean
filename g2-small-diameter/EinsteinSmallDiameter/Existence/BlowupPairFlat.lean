import EinsteinSmallDiameter.Existence.BlowupPairSteps
import EinsteinSmallDiameter.Existence.PairChartFactor
import EinsteinSmallDiameter.Existence.BlowupEquation
import EinsteinSmallDiameter.Existence.BlowupPairFlatAux1
import EinsteinSmallDiameter.Existence.BlowupPairFlatAux2
import EinsteinSmallDiameter.Existence.BlowupDeletedSteps

/-!
# Flat case of the uniform estimate for the gauge pairs `(V,u)` through the pair chart layer

The limit equation is
`dhatComp φ₀ Vf uf = 0` (`pf_limit_dhat_zero`, from two convergence lemmas, mirror of
`flat_limit_equation'`), turned into the table system for `(V, c·u)` by `pf_table` (`c` from `pcs_bridge`).
(The `dhatTable` system for the UNSCALED limit pair holds only if Lean's normalisation of `𝔻̂`
reproduces the table exactly, so it is not used.)
`lem_passing_flat_pair'` carries `ul = c · u∞`; its mean-value clause is stated up to a non-zero
factor. `pair_flat_absurd''` is derived from it.

Lemmas: `pf_dhat_tendsto_zero`, `pf_dhat_tendsto_limit`, `pf_table`,
`lem_passing_flat_pair'` (assembly).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set

namespace EinsteinSmallDiameter
namespace Existence

open Models Construction

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

/-- `dhatComp` at `y` of the rescaled readings in the model chart centred at `y` of the member
`φs n`: background `ρ⁻³Ψ^*φ`, 1-form `w⁻¹ρ⁻¹Ψ^*V♭`, function `w⁻¹Ψ^*u` (pair analogue of `flatDT`). -/
noncomputable def flatDH {H : L2Hyps D α δ} {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M}
    (S : FlatSeq H i x) (P : ContraPairs H i x) (φs : ℕ → ℕ) (y : E7) (n : ℕ) : Alt 1 × Alt 0 :=
  dhatComp (M := E7)
    (fun q => ((D (i (φs n))).ρ (x (φs n)))⁻¹ ^ 3 • chartReading (S.Ψ (φs n) y) (D (i (φs n))).φ q)
    (rescReadK (D (i (φs n))) δ (x (φs n)) 1 (S.Ψ (φs n) y) (flatφ (D (i (φs n))).φ (P.V (φs n))))
    (rescReadK (D (i (φs n))) δ (x (φs n)) 0 (S.Ψ (φs n) y)
      (TauCeti.RoughForm.ofFunction 𝓘₇ (P.u (φs n)))) y

set_option maxHeartbeats 800000 in
/-- **Lemma (the rescaled `𝔻̂` tends to `0`).** Copy of
`flat_dT_tendsto_zero` (`BlowupEquation.lean`, proof included there) WITHOUT the `τ₀` term:
eventually `y` is admissible and `Ψ_n y` a local diffeomorphism near `y` (`be_adm_point`,
`flatChart_invertible`); `dhatComp` is linear in `(v, f)` (as `pcs_symbols`), so with
`W = w(x)⁻¹`, `s = ρ(x)`: `flatDH = W · dhatComp(s⁻³Ψ^*φ, s⁻¹Ψ^*V♭, Ψ^*u)(y)
= W · (Ψ^*𝔻(V,u)(y), s Ψ^*(d*V♭)(y))` by `dhatComp_natural` (`c = Ψ_n y`, scaling `s⁻¹`); then (A8)
(`S.atlas`) bounds each term by the `C^{0,α}_{δ;1}` norms of `𝔻(V,u)` and `d*V♭` (factors `ρ^{1−k}`,
`k = 1, 0`) times bounded ratios, and these norms tend to `0` (`P.hD`). -/
theorem pf_dhat_tendsto_zero (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : FlatSeq H i x) (P : ContraPairs H i x) {φs : ℕ → ℕ}
    (hφs : StrictMono φs) {L : Set E7} (hL : IsClosed L)
    (hdist : TendstoLocallyUniformly (fun n (p : E7) => infDist p (S.m (φs n)).L)
      (fun p => infDist p L) atTop) :
    ∀ y ∈ Lᶜ, Tendsto (flatDH S P φs y) atTop (𝓝 0) := by
  intro y hy
  obtain ⟨d, hd, hdL, hev⟩ := be_adm_point H S hφs hL hdist hy
  have hHe := S.he.comp hφs.tendsto_atTop
  obtain ⟨Λ, hΛ, η, hη, hframe⟩ := be_frame_bound
  have hc₀ := H.G.c₀_pos
  have hd1 : 0 < min d 1 := lt_min hd one_pos
  set dm : ℝ := min d 1 / 2 with hdm
  have hdmpos : 0 < dm := half_pos hd1
  have hδ0 : δ ≤ 0 := H.hδ0.le
  have hinvE := hφs.tendsto_atTop.eventually (flatChart_invertible H S)
  have hDφ := P.hD.comp hφs.tendsto_atTop
  have hfin : ∀ᶠ n in atTop, ((H.G.atlas (i (φs n))).weightedNorm 0 δ 1
      (diracForm (D (i (φs n))).φ (P.V (φs n)) (P.u (φs n))) +
      (H.G.atlas (i (φs n))).weightedNorm 0 δ 1 (TauCeti.RoughForm.ofFunction 𝓘₇
        (codiff1 (D (i (φs n))).φ (flatφ (D (i (φs n))).φ (P.V (φs n)))))) < ⊤ :=
    hDφ.eventually (Iio_mem_nhds ENNReal.zero_lt_top)
  obtain ⟨εn, hεn⟩ : ∃ εn : ℕ → ℝ≥0∞, εn = fun n =>
      ((H.G.atlas (i (φs n))).weightedNorm 0 δ 1
      (diracForm (D (i (φs n))).φ (P.V (φs n)) (P.u (φs n))) +
      (H.G.atlas (i (φs n))).weightedNorm 0 δ 1 (TauCeti.RoughForm.ofFunction 𝓘₇
        (codiff1 (D (i (φs n))).φ (flatφ (D (i (φs n))).φ (P.V (φs n)))))) := ⟨_, rfl⟩
  have hfin' : ∀ᶠ n in atTop, εn n < ⊤ := by rw [hεn]; exact hfin
  have hEt' : Tendsto (fun n => (εn n).toReal) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hDφ
    rw [ENNReal.toReal_zero] at h
    rw [hεn]
    exact h
  have hmax : Tendsto (fun n => max (S.e (φs n)) 0) atTop (𝓝 0) := by
    simpa using hHe.max (tendsto_const_nhds (x := (0 : ℝ)))
  have hrad : ∀ n, d ≤ infDist y (S.m (φs n)).L → 0 < (S.m (φs n)).rad y := fun n hdn => by
    unfold FlatModel.rad; exact lt_min one_pos (by linarith)
  have hbb : ∀ᶠ n in atTop, ‖((D (i (φs n))).ρ (x (φs n)))⁻¹ ^ 3 •
      chartReading (S.Ψ (φs n) y) (D (i (φs n))).φ y - stdPhi‖ ≤ max (S.e (φs n)) 0 := by
    filter_upwards [hev] with n hn
    obtain ⟨hadm, hdn, -⟩ := hn
    have hr := hrad n hdn
    obtain ⟨-, h2, -⟩ := S.charts (φs n)
    exact be_ofReal_le_max ((be_norm_le_holderENormOn_one (α := α) (fun p =>
      ((D (i (φs n))).ρ (x (φs n)))⁻¹ ^ 3 • chartReading (S.Ψ (φs n) y) (D (i (φs n))).φ p - stdPhi)
      (mem_ball_self hr)).trans (h2 y hadm).1)
  have hbb2 : ∀ᶠ n in atTop, ‖((D (i (φs n))).ρ (x (φs n)))⁻¹ ^ 3 •
      chartReading (S.Ψ (φs n) y) (D (i (φs n))).φ y - stdPhi‖ ≤ η / 2 := by
    filter_upwards [hbb, hmax.eventually (Iio_mem_nhds (half_pos hη))] with n h1 h2
    exact h1.trans h2.le
  have hdE : ∀ᶠ n in atTop, dm ≤ (D (i (φs n))).ρ (S.Ψ (φs n) y y) / (D (i (φs n))).ρ (x (φs n)) := by
    filter_upwards [hev, hHe.eventually (Iio_mem_nhds hdmpos)] with n hn he
    obtain ⟨hadm, hdn, -⟩ := hn
    have hr := hrad n hdn
    obtain ⟨-, h2, -⟩ := S.charts (φs n)
    have hb := (h2 y hadm).2 y (mem_ball_self hr)
    have hdinf : min d 1 ≤ (S.m (φs n)).dInf y := by
      unfold FlatModel.dInf
      cases hc : (S.m (φs n)).cap with
      | none =>
        show min d 1 ≤ infDist y (S.m (φs n)).L
        exact (min_le_left _ _).trans hdn
      | some c =>
        show min d 1 ≤ min (infDist y (S.m (φs n)).L) c
        exact le_min ((min_le_left _ _).trans hdn) ((min_le_right _ _).trans ((S.m (φs n)).cap_ge c hc))
    have he' : S.e (φs n) < dm := he
    have := (abs_le.1 hb).1
    linarith
  have hn : ∀ᶠ n in atTop,
      ‖(flatDH S P φs y n).1‖ ≤ Λ ^ (0 + 1) * H.G.C₀ ^ (((0 + 1 : ℕ) : ℝ) / 2) *
        (dm ^ δ * dm⁻¹ * (εn n).toReal) ∧
      ‖(flatDH S P φs y n).2‖ ≤ Λ ^ 0 * H.G.C₀ ^ (((0 : ℕ) : ℝ) / 2) *
        (dm ^ δ * dm⁻¹ * (εn n).toReal) := by
    filter_upwards [hev, hinvE, hfin', hbb2, hdE] with n hn hinv hf hb2 hdn'
    obtain ⟨hadm, hdn, -⟩ := hn
    have hr := hrad n hdn
    have hup : ∀ v, ‖frame (((D (i (φs n))).ρ (x (φs n)))⁻¹ ^ 3 •
        chartReading (S.Ψ (φs n) y) (D (i (φs n))).φ y) v‖ ≤ Λ * ‖v‖ := fun v =>
      (hframe _ (lt_of_le_of_lt hb2 (half_lt_self hη))).2 v
    have hP1 : (H.G.atlas (i (φs n))).weightedNorm 0 δ 1
        (diracForm (D (i (φs n))).φ (P.V (φs n)) (P.u (φs n))) ≤ εn n := by
      rw [hεn]; exact le_self_add
    have hP2 : (H.G.atlas (i (φs n))).weightedNorm 0 δ 1 (TauCeti.RoughForm.ofFunction 𝓘₇
        (codiff1 (D (i (φs n))).φ (flatφ (D (i (φs n))).φ (P.V (φs n))))) ≤ εn n := by
      rw [hεn]; exact le_add_self
    exact bpf_zero_step (D (i (φs n))) (H.G.atlas (i (φs n))) hc₀ hδ0 (x (φs n))
      ((S.charts (φs n)).1 y) isOpen_ball (mem_ball_self hr) (fun p hp => hinv y hadm p hp) hΛ hup
      (P.V (φs n)) (P.u (φs n)) (P.smoothV (φs n)) (P.smoothu (φs n)) hf.ne hP1 hP2 hdmpos hdn'
  have hlim : ∀ K : ℝ, Tendsto (fun n => K * (dm ^ δ * dm⁻¹ * (εn n).toReal)) atTop (𝓝 0) := fun K => by
    simpa using (hEt'.const_mul (dm ^ δ * dm⁻¹)).const_mul K
  have z1 : Tendsto (fun n => (flatDH S P φs y n).1) atTop (𝓝 0) :=
    squeeze_zero_norm' (hn.mono fun n h => h.1) (hlim _)
  have z2 : Tendsto (fun n => (flatDH S P φs y n).2) atTop (𝓝 0) :=
    squeeze_zero_norm' (hn.mono fun n h => h.2) (hlim _)
  exact z1.prodMk_nhds z2

set_option maxHeartbeats 800000 in
theorem bpf_limit_main (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : FlatSeq H i x) (P : ContraPairs H i x) {φs : ℕ → ℕ}
    (hφs : StrictMono φs) {L : Set E7} (hL : IsClosed L) {Vf : E7 → Alt 1} {uf : E7 → Alt 0}
    (hV1 : ContDiffOn ℝ 1 Vf Lᶜ) (hu1 : ContDiffOn ℝ 1 uf Lᶜ)
    (hV : FlatReadConvK S (fun n => flatφ (D (i n)).φ (P.V n)) φs L Vf)
    (hU : FlatReadConvK S (fun n => TauCeti.RoughForm.ofFunction 𝓘₇ (P.u n)) φs L uf)
    (hdist : TendstoLocallyUniformly (fun n (p : E7) => infDist p (S.m (φs n)).L)
      (fun p => infDist p L) atTop) :
    ∀ y ∈ Lᶜ, Tendsto (flatDH S P φs y) atTop
      (𝓝 (dhatComp (M := E7) (fun _ => stdPhi) (fun p => Vf p) (fun p => uf p) y)) := by
  intro y hy
  obtain ⟨d, hd, hdL, hev⟩ := be_adm_point H S hφs hL hdist hy
  obtain ⟨symA, symB, hAeq, hBeq, hAsm, hBsm⟩ := pcs_symbols
  have hradpos : ∀ n, d ≤ infDist y (S.m (φs n)).L → 0 < (S.m (φs n)).rad y := by
    intro n hdn; unfold FlatModel.rad; exact lt_min one_pos (by linarith)
  have hev' : ∀ᶠ n in atTop, y ∈ (S.m (φs n)).Adm (S.R (φs n)) ∧ 0 < (S.m (φs n)).rad y :=
    hev.mono fun n hn => ⟨hn.1, hradpos n hn.2.1⟩
  obtain ⟨bg, hbg, hbgC, h1, h3⟩ := bpf_bg_jets H S hφs y hev'
  obtain ⟨zv, hzv⟩ : ∃ zv : ℕ → E7 → Alt 1, zv = fun n => rescReadK (D (i (φs n))) δ (x (φs n)) 1
      (S.Ψ (φs n) y) (flatφ (D (i (φs n))).φ (P.V (φs n))) := ⟨_, rfl⟩
  obtain ⟨zf, hzf⟩ : ∃ zf : ℕ → E7 → Alt 0, zf = fun n => rescReadK (D (i (φs n))) δ (x (φs n)) 0
      (S.Ψ (φs n) y) (TauCeti.RoughForm.ofFunction 𝓘₇ (P.u (φs n))) := ⟨_, rfl⟩
  have hzvC : ∀ n, ContDiff ℝ 1 (zv n) := fun n => by
    rw [hzv]
    exact rescReadK_contDiff _ δ _ 1 ((S.charts (φs n)).1 y) (P.smoothV (φs n))
  have hzfC : ∀ n, ContDiff ℝ 1 (zf n) := fun n => by
    rw [hzf]
    exact rescReadK_contDiff _ δ _ 0 ((S.charts (φs n)).1 y)
      (TauCeti.isSmoothForm_ofFunction_iff.2 (P.smoothu (φs n)))
  obtain ⟨hv1, hv2⟩ := bpf_conv_pt S hV hy hev'
  obtain ⟨hf1, hf2⟩ := bpf_conv_pt S hU hy hev'
  have hfl : flatDH S P φs y = fun n => dhatComp (M := E7) (bg n) (zv n) (zf n) y := by
    funext n
    rw [hbg, hzv, hzf]; rfl
  rw [hfl]
  subst hzv hzf
  exact bpf_limit_abstract symA symB hAeq hBeq hAsm hBsm hL hV1 hu1 hy bg _ _ hbgC hzvC hzfC h1 h3 hv1 hf1 hv2 hf2

/-- **Lemma (continuity of `𝔻̂` in `C¹`).** Copy of `flat_dT_tendsto_limit`
(`BlowupEquation.lean`): by `pcs_jet` (backgrounds `C²`, positive near `y`; readings `C¹` near `y`)
both sides are continuous functions (`pcs_symbols`: `symA`, `symB` smooth near positive forms) of the
1-jets at `y`; the background jets converge to `(φ₀, 0)` ((B1′) of `S.charts`), the reading jets to
those of `Vf`, `uf` (`hV`, `hU` with the compact `{y}`, centre `v = y`). -/
theorem pf_dhat_tendsto_limit (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : FlatSeq H i x) (P : ContraPairs H i x) {φs : ℕ → ℕ}
    (hφs : StrictMono φs) {L : Set E7} (hL : IsClosed L) {Vf : E7 → Alt 1} {uf : E7 → Alt 0}
    (hV1 : ContDiffOn ℝ 1 Vf Lᶜ) (hu1 : ContDiffOn ℝ 1 uf Lᶜ)
    (hV : FlatReadConvK S (fun n => flatφ (D (i n)).φ (P.V n)) φs L Vf)
    (hU : FlatReadConvK S (fun n => TauCeti.RoughForm.ofFunction 𝓘₇ (P.u n)) φs L uf)
    (hdist : TendstoLocallyUniformly (fun n (p : E7) => infDist p (S.m (φs n)).L)
      (fun p => infDist p L) atTop) :
    ∀ y ∈ Lᶜ, Tendsto (flatDH S P φs y) atTop
      (𝓝 (dhatComp (M := E7) (fun _ => stdPhi) (fun p => Vf p) (fun p => uf p) y)) :=
  bpf_limit_main H hi S P hφs hL hV1 hu1 hV hU hdist

/-- **The limit pair solves `𝔻̂₀ = 0` off `L` (from the two lemmas above).** -/
theorem pf_limit_dhat_zero (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : FlatSeq H i x) (P : ContraPairs H i x) {φs : ℕ → ℕ}
    (hφs : StrictMono φs) {L : Set E7} (hL : IsClosed L) {Vf : E7 → Alt 1} {uf : E7 → Alt 0}
    (hV1 : ContDiffOn ℝ 1 Vf Lᶜ) (hu1 : ContDiffOn ℝ 1 uf Lᶜ)
    (hV : FlatReadConvK S (fun n => flatφ (D (i n)).φ (P.V n)) φs L Vf)
    (hU : FlatReadConvK S (fun n => TauCeti.RoughForm.ofFunction 𝓘₇ (P.u n)) φs L uf)
    (hdist : TendstoLocallyUniformly (fun n (p : E7) => infDist p (S.m (φs n)).L)
      (fun p => infDist p L) atTop) :
    ∀ y ∈ Lᶜ, dhatComp (M := E7) (fun _ => stdPhi) (fun p => Vf p) (fun p => uf p) y = 0 :=
  fun y hy => tendsto_nhds_unique
    (pf_dhat_tendsto_limit H hi S P hφs hL hV1 hu1 hV hU hdist y hy)
    (pf_dhat_tendsto_zero H hi S P hφs hL hdist y hy)

/-- **Lemma (bridge to the table on the model space).** With `c ≠ 0` the constant
of `pcs_bridge`: if `dhatComp φ₀ Vf uf = 0` on an open `U` (`Vf, uf` `C¹` there), then
`(V, c·u) = (vecOfAlt1 ∘ Vf, c · funOfAlt0 ∘ uf)` solves the `dhatTable` system on `U`.
Proof: `pcs_jet` at the constant background (`Dbg = 0`; `symBDH stdPhi 0 = 0`: `dhatComp` of constant
forms vanishes, `mextDeriv` of a constant form is `0`), so `∑ⱼ symDH φ₀ j (∂ⱼVf, ∂ⱼuf) = 0`; apply
`pcCoord` and `pcs_bridge` (divide row `m` by `a` or `b`); the derivative of
`pairCoef (vecOfAlt1 ∘ Vf) (c · funOfAlt0 ∘ uf)` in direction `eⱼ` has components
`t_n · pcCoord(∂ⱼVf, ∂ⱼuf)_n` (`bfD_coord_vecOfAlt1`, `pcCoord_apply`); `DiracTable.opA`
unfolds to `∑ⱼ vʲ Aⱼ` (`Matrix.toEuclideanLin`). Truth: given `pcs_bridge`, a finite linear identity. -/
theorem pf_table : ∃ c : ℝ, c ≠ 0 ∧ ∀ (U : Set E7) (Vf : E7 → Alt 1) (uf : E7 → Alt 0),
    IsOpen U → ContDiffOn ℝ 1 Vf U → ContDiffOn ℝ 1 uf U →
    (∀ y ∈ U, dhatComp (M := E7) (fun _ => stdPhi) (fun p => Vf p) (fun p => uf p) y = 0) →
    ∀ y ∈ U, ∑ j, dhatTable.opA (Pi.single j 1)
      (fderiv ℝ (pairCoef (fun p => vecOfAlt1 (Vf p)) (fun p => c * funOfAlt0 (uf p))) y
        (EuclideanSpace.single j 1)) = 0 :=
  bpf_table

theorem bpf_assembly (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : FlatSeq H i x) (P : ContraPairs H i x)
    (c : ℝ) (hc : c ≠ 0)
    (htab : ∀ (U : Set E7) (Vf : E7 → Alt 1) (uf : E7 → Alt 0),
      IsOpen U → ContDiffOn ℝ 1 Vf U → ContDiffOn ℝ 1 uf U →
      (∀ y ∈ U, dhatComp (M := E7) (fun _ => stdPhi) (fun p => Vf p) (fun p => uf p) y = 0) →
      ∀ y ∈ U, ∑ j, dhatTable.opA (Pi.single j 1)
        (fderiv ℝ (pairCoef (fun p => vecOfAlt1 (Vf p)) (fun p => c * funOfAlt0 (uf p))) y
          (EuclideanSpace.single j 1)) = 0) :
    ∃ (φs : ℕ → ℕ) (𝓕 : Set (AffineSubspace ℝ E7)) (Vl : E7 → E7) (ul : E7 → ℝ) (C : ℝ),
      StrictMono φs ∧ DeletedFamily 𝓕 S.N ∧ (0 : E7) ∉ deletedSet 𝓕 ∧
      ContDiffOn ℝ 1 (pairCoef Vl ul) (deletedSet 𝓕)ᶜ ∧
      (∀ y ∉ deletedSet 𝓕, ∑ j, dhatTable.opA (Pi.single j 1)
        (fderiv ℝ (pairCoef Vl ul) y (EuclideanSpace.single j 1)) = 0) ∧
      (∀ p ∉ deletedSet 𝓕, ‖pairCoef Vl ul p‖ ≤ C * infDist p (deletedSet 𝓕) ^ δ) ∧
      pairCoef Vl ul 0 ≠ 0 ∧
      ((∀ n, (S.m n).cap = none) → ¬ BddAbove (range fun p : E7 => infDist p (deletedSet 𝓕))) ∧
      ((∀ n, (S.m n).cap.isSome) →
        (∀ A ∈ H.models.grp.Fg, ∃ b : E7, ∀ p ∉ deletedSet 𝓕, A p + b ∉ deletedSet 𝓕 ∧
          Vl (A p + b) = A (Vl p) ∧ ul (A p + b) = ul p) ∧
        ∀ (V₀ : E7) (u₀ : ℝ), (∀ p ∉ deletedSet 𝓕, Vl p = V₀ ∧ ul p = u₀) →
          ∃ c' : ℝ, c' ≠ 0 ∧
            Tendsto (fun n => ((D (i (φs n))).w δ (x (φs n)))⁻¹ * (D (i (φs n))).intU (P.u (φs n)))
              atTop (𝓝 (c' * u₀))) := by
  classical
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 (flat_base_dist H S)
  have hψ0 : StrictMono (fun n : ℕ => n + n₀) := fun a b h => Nat.add_lt_add_right h n₀
  obtain ⟨φ1, 𝓕, hφ1, hloc, hne, hconv1⟩ := deleted_set_subseq' S.N (max S.Dm 2)
    (fun n => (S.m (n + n₀)).comps)
    (fun n P hP => (S.m (n + n₀)).codim P hP)
    (fun n x' => ⟨((S.m (n + n₀)).locFin x').1,
      ((S.m (n + n₀)).locFin x').2.trans (S.good (n + n₀)).1⟩)
    (fun n => (hn₀ (n + n₀) (Nat.le_add_left _ _)).1)
    (fun n => (hn₀ (n + n₀) (Nat.le_add_left _ _)).2)
  have hψ : StrictMono ((fun n : ℕ => n + n₀) ∘ φ1) := hψ0.comp hφ1
  set S2 := (S.comp _ hψ0).comp φ1 hφ1 with hS2
  set P2 := (P.comp _ hψ0).comp φ1 hφ1 with hP2
  have hi2 : Tendsto ((i ∘ fun n : ℕ => n + n₀) ∘ φ1) atTop atTop :=
    (hi.comp hψ0.tendsto_atTop).comp hφ1.tendsto_atTop
  have hdist2 : TendstoLocallyUniformly (fun n (p : E7) => infDist p (S2.m n).L)
      (fun p => infDist p (deletedSet 𝓕)) atTop := hconv1
  have hL : IsClosed (deletedSet 𝓕) := hloc.isClosed
  -- readings of `V♭` then of `u`
  obtain ⟨φa, Vf, hφa, hVC1, hVc⟩ := flat_readings_limit_k' H hi2 S2
    (fun n => flatφ (D (((i ∘ fun n : ℕ => n + n₀) ∘ φ1) n)).φ (P2.V n)) P2.smoothV
    (fun n => le_trans le_self_add (P2.bound n)) 𝓕 hloc hdist2
  set S3 := S2.comp φa hφa with hS3
  set P3 := P2.comp φa hφa with hP3
  have hdist3 : TendstoLocallyUniformly (fun n (p : E7) => infDist p (S3.m n).L)
      (fun p => infDist p (deletedSet 𝓕)) atTop := bpf_tlu_comp hdist2 φa hφa.tendsto_atTop
  obtain ⟨ψ, uf, hψs, huC1, hUc⟩ := flat_readings_limit_k' H (hi2.comp hφa.tendsto_atTop) S3
    (fun n => TauCeti.RoughForm.ofFunction 𝓘₇ (P3.u n))
    (fun n => TauCeti.isSmoothForm_ofFunction_iff.2 (P3.smoothu n))
    (fun n => le_trans le_add_self (P3.bound n)) 𝓕 hloc hdist3
  have hφs : StrictMono (φa ∘ ψ) := hφa.comp hψs
  have hV : FlatReadConvK S2 (fun n => flatφ (D (((i ∘ fun n : ℕ => n + n₀) ∘ φ1) n)).φ (P2.V n))
      (φa ∘ ψ) (deletedSet 𝓕) Vf := hVc.comp hψs
  have hU : FlatReadConvK S2 (fun n => TauCeti.RoughForm.ofFunction 𝓘₇ (P2.u n))
      (φa ∘ ψ) (deletedSet 𝓕) uf := hUc
  have hdist4 := bpf_tlu_comp hdist2 (φa ∘ ψ) hφs.tendsto_atTop
  obtain ⟨h0L, hne0, C, hCb⟩ := pair_limit_props H hi2 S2 P2 hφs hL hV hU hdist4
  have hVC1' : ContDiffOn ℝ 1 Vf (deletedSet 𝓕)ᶜ := hVC1
  have heq0 := pf_limit_dhat_zero H hi2 S2 P2 hφs hL hVC1' huC1 hV hU hdist4
  have hOp : IsOpen (deletedSet 𝓕)ᶜ := hL.isOpen_compl
  have heq := htab _ Vf uf hOp hVC1' huC1 heq0
  have hC1 : ContDiffOn ℝ 1 (pairCoef (fun p => vecOfAlt1 (Vf p)) (fun p => c * funOfAlt0 (uf p)))
      (deletedSet 𝓕)ᶜ := by
    rw [bpf_pairCoef_eq]
    exact ((bpfDiag c).comp (pcCoord : (Alt 1 × Alt 0) →L[ℝ] EuclideanSpace ℝ (Fin 8))).contDiff.comp_contDiffOn
      (hVC1'.prodMk huC1)
  have hunc : (∀ n, (S.m n).cap = none) →
      ¬ BddAbove (range fun p : E7 => infDist p (deletedSet 𝓕)) := by
    intro hnone
    refine unbounded_of_rate hdist2 S.Cu (fun n T hT => ?_)
    exact (S.good (φ1 n + n₀)).2.2 (hnone _) T hT
  have hne1 : pairCoef (fun p => vecOfAlt1 (Vf p)) (fun p => c * funOfAlt0 (uf p)) 0 ≠ 0 := by
    intro h
    rw [bpf_pairCoef_scale] at h
    apply hne0
    ext m
    have := congrArg (fun v => v m) h
    rw [bpfDiag_apply] at this
    by_cases hm : m.val < 7
    · simpa [hm] using this
    · simp only [hm, if_false] at this
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' hc
      · simpa using h'
  have hbd : ∀ p ∉ deletedSet 𝓕, ‖pairCoef (fun p => vecOfAlt1 (Vf p))
      (fun p => c * funOfAlt0 (uf p)) p‖ ≤ (‖bpfDiag c‖ * C) * infDist p (deletedSet 𝓕) ^ δ := by
    intro p hp
    rw [bpf_pairCoef_scale]
    calc ‖bpfDiag c (pairCoef (fun p => vecOfAlt1 (Vf p)) (fun p => funOfAlt0 (uf p)) p)‖
        ≤ ‖bpfDiag c‖ * ‖pairCoef (fun p => vecOfAlt1 (Vf p)) (fun p => funOfAlt0 (uf p)) p‖ :=
          (bpfDiag c).le_opNorm _
      _ ≤ ‖bpfDiag c‖ * (C * infDist p (deletedSet 𝓕) ^ δ) :=
          mul_le_mul_of_nonneg_left (hCb p hp) (norm_nonneg _)
      _ = _ := by ring
  rcases S.capType with hcap | hnone
  · have hcapS2 : ∀ n, (S2.m n).cap.isSome := fun n => hcap _
    have hrep : ∀ (n : ℕ) (A : H.models.grp.Fg), ∃ g : AllowedMap,
        g ∈ (S2.m ((φa ∘ ψ) n)).allowed ∧ g.A = A ∧ ‖g.b‖ ≤ S.Dm := by
      intro n A
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (hcap (φ1 ((φa ∘ ψ) n) + n₀))
      obtain ⟨g, hg, hgA, hgb⟩ := ((S.good _).2.1 d hd).2.2 A A.2
      exact ⟨g, hg, hgA, hgb⟩
    choose g hg hgA hgb using hrep
    obtain ⟨ψ2, bl, hψ2, hbl⟩ := allowed_reps_subseq S.Dm (fun n A => (g n A).b) hgb
    refine ⟨(fun n => n + n₀) ∘ φ1 ∘ (φa ∘ ψ) ∘ ψ2, 𝓕, fun p => vecOfAlt1 (Vf p),
      fun p => c * funOfAlt0 (uf p), ‖bpfDiag c‖ * C, ?_, hloc, h0L, hC1, heq, hbd, hne1, hunc, ?_⟩
    · exact hψ.comp (hφs.comp hψ2)
    · intro _
      have hV' := hV.comp hψ2
      have hU' := hU.comp hψ2
      have hdist' := bpf_tlu_comp hdist4 ψ2 hψ2.tendsto_atTop
      refine ⟨fun A hA => ⟨bl ⟨A, hA⟩, ?_⟩, ?_⟩
      · intro p hp
        obtain ⟨h1, h2, h3⟩ := pair_limit_invariant' H S2 P2 (hφs.comp hψ2) hL hne hV' hU' hdist' A
          (fun n => g (ψ2 n) ⟨A, hA⟩) (fun n => hg (ψ2 n) _) (fun n => hgA _ _) (bl ⟨A, hA⟩) (hbl _) p hp
        exact ⟨h1, h2, by show c * funOfAlt0 (uf (A p + bl ⟨A, hA⟩)) = c * funOfAlt0 (uf p); rw [h3]⟩
      · intro V₀ u₀ hVu
        refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
        have hu₀ : ∀ p ∉ deletedSet 𝓕, funOfAlt0 (uf p) = u₀ / c := fun p hp =>
          (eq_div_iff hc).2 (by have := (hVu p hp).2; simp only at this; linarith)
        have := pair_mean_value H hi2 S2 P2 (hφs.comp hψ2) hL hU' hdist' hcapS2 (u₀ / c) hu₀
        rwa [div_eq_inv_mul] at this
  · refine ⟨(fun n => n + n₀) ∘ φ1 ∘ (φa ∘ ψ), 𝓕, fun p => vecOfAlt1 (Vf p),
      fun p => c * funOfAlt0 (uf p), ‖bpfDiag c‖ * C, hψ.comp hφs, hloc, h0L, hC1, heq, hbd, hne1,
      hunc, ?_⟩
    intro hc'
    exact absurd (hc' 0) (by simp [hnone 0])

/-- **Lemma (passing to the limit for pairs; flat case; assembly).** The limit function is `ul = c · u∞` (`c` of `pf_table`) and the
mean-value clause holds up to a non-zero factor (`c⁻¹`).
Proof (as `lem_passing_flat`, `UniformEstimates.lean`): `flat_base_dist` + `deleted_set_subseq'` give
`𝓕` and a subsequence with `hdist`; `flat_readings_limit_k'` for `k = 1` (`V♭`; bound from `P.bound`)
then for `k = 0` (`u`) on the subsequence (`FlatSeq.comp`, `FlatReadConvK.comp`); `Vl := vecOfAlt1 ∘ Vf`,
`ul := c · funOfAlt0 ∘ uf`; `C¹`: from `hV1`, `hu1`; equation: `pf_limit_dhat_zero` + `pf_table` with
`U = Lᶜ`; decay, `0 ∉ L`, non-vanishing at `0`: `pair_limit_props` (scaling by `max 1 |c|`, `c ≠ 0`);
uncapped: `unbounded_of_rate`; capped: `allowed_reps_subseq`, `pair_limit_invariant'` (with
`L.Nonempty` from `deletedSet`/(A7), as `lem_passing_flat`), `pair_mean_value` (limit `u₀/c`). -/
theorem lem_passing_flat_pair' (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : FlatSeq H i x) (P : ContraPairs H i x) :
    ∃ (φs : ℕ → ℕ) (𝓕 : Set (AffineSubspace ℝ E7)) (Vl : E7 → E7) (ul : E7 → ℝ) (C : ℝ),
      StrictMono φs ∧ DeletedFamily 𝓕 S.N ∧ (0 : E7) ∉ deletedSet 𝓕 ∧
      ContDiffOn ℝ 1 (pairCoef Vl ul) (deletedSet 𝓕)ᶜ ∧
      (∀ y ∉ deletedSet 𝓕, ∑ j, dhatTable.opA (Pi.single j 1)
        (fderiv ℝ (pairCoef Vl ul) y (EuclideanSpace.single j 1)) = 0) ∧
      (∀ p ∉ deletedSet 𝓕, ‖pairCoef Vl ul p‖ ≤ C * infDist p (deletedSet 𝓕) ^ δ) ∧
      pairCoef Vl ul 0 ≠ 0 ∧
      ((∀ n, (S.m n).cap = none) → ¬ BddAbove (range fun p : E7 => infDist p (deletedSet 𝓕))) ∧
      ((∀ n, (S.m n).cap.isSome) →
        (∀ A ∈ H.models.grp.Fg, ∃ b : E7, ∀ p ∉ deletedSet 𝓕, A p + b ∉ deletedSet 𝓕 ∧
          Vl (A p + b) = A (Vl p) ∧ ul (A p + b) = ul p) ∧
        ∀ (V₀ : E7) (u₀ : ℝ), (∀ p ∉ deletedSet 𝓕, Vl p = V₀ ∧ ul p = u₀) →
          ∃ c' : ℝ, c' ≠ 0 ∧
            Tendsto (fun n => ((D (i (φs n))).w δ (x (φs n)))⁻¹ * (D (i (φs n))).intU (P.u (φs n)))
              atTop (𝓝 (c' * u₀))) := by
  obtain ⟨c, hc, htab⟩ := pf_table
  exact bpf_assembly H hi S P c hc htab

/-- **Flat case of the uniform estimate for the gauge pairs `(V,u)` (from `lem_passing_flat_pair'`).** Proof: `flat_liouville dhatTable`; capped:
constant pair, `V₀ = 0` by `noFixed`, `c'u₀ = 0` from `P.hInt` and `w⁻¹ ≤ 1`, so `u₀ = 0`. -/
theorem pair_flat_absurd'' (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : FlatSeq H i x) (P : ContraPairs H i x) : False := by
  obtain ⟨φs, 𝓕, Vl, ul, C, hφs, hloc, h0, hC1, heq, hbd, hne, hunb, hcapd⟩ :=
    lem_passing_flat_pair' H hi S P
  obtain ⟨⟨c', hc'⟩, hzero⟩ := DiracTable.flat_liouville dhatTable (fun l => Pi.single l 1)
    (fun l l' => DiracTable.single_dot l l') 𝓕 hloc.1 S.N hloc.2 H.hδ H.hδ0 (pairCoef Vl ul) hC1
    heq hbd
  rcases S.capType with hcap | hcap
  · obtain ⟨hinv, hlim⟩ := hcapd hcap
    have hconst : ∀ p ∉ deletedSet 𝓕, Vl p = Vl 0 ∧ ul p = ul 0 := fun p hp =>
      pairCoef_inj ((hc' p hp).trans (hc' 0 h0).symm)
    have hV0 : Vl 0 = 0 := by
      refine H.models.grp.noFixed (Vl 0) fun A hA => ?_
      obtain ⟨b, hb⟩ := hinv A hA
      obtain ⟨hb1, hb2, -⟩ := hb 0 h0
      rw [← hb2, (hconst _ hb1).1]
    have hu0 : ul 0 = 0 := by
      obtain ⟨c'', hc''0, hc''⟩ := hlim (Vl 0) (ul 0) hconst
      have hz : c'' * ul 0 = 0 := by
        refine tendsto_nhds_unique hc'' ?_
        refine squeeze_zero_norm (fun n => ?_) (P.hInt.comp hφs.tendsto_atTop)
        have hLb : 0 < (D (i (φs n))).Lb :=
          (D (i (φs n))).gs_pos.trans ((D (i (φs n))).gs_lt.trans (D (i (φs n))).LT_lt)
        have hw0 : 0 ≤ ((D (i (φs n))).w δ (x (φs n)))⁻¹ :=
          inv_nonneg.2 (Real.rpow_nonneg (div_nonneg ((D (i (φs n))).ρ_pos _).le hLb.le) _)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0]
        calc ((D (i (φs n))).w δ (x (φs n)))⁻¹ * |(D (i (φs n))).intU (P.u (φs n))|
            ≤ 1 * |(D (i (φs n))).intU (P.u (φs n))| :=
              mul_le_mul_of_nonneg_right (w_inv_le_one _ H.hδ0.le _) (abs_nonneg _)
          _ = _ := one_mul _
      exact (mul_eq_zero.1 hz).resolve_left hc''0
    exact hne (pairCoef_zero hV0 hu0)
  · exact hne (hzero (hunb hcap) 0 h0)

end Existence
end EinsteinSmallDiameter
