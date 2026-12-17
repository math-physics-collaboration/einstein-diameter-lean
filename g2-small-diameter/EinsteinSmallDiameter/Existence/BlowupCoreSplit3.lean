import EinsteinSmallDiameter.Existence.BlowupCoreSplit2
import EinsteinSmallDiameter.Existence.BlowupCoreSplit3Aux1
import EinsteinSmallDiameter.Existence.BlowupCoreSplit3Aux2
import EinsteinSmallDiameter.Existence.BlowupCoreSplit3Aux3
import EinsteinSmallDiameter.Existence.BlowupCoreSplit3Aux4

/-!
# Core blow-up, split 3: the model form `phiNκ`, the background readings, decay and non-vanishing

* `phiNκ` facts: `bcs3_phiNκ_eq` (affine in `κ²`), `bcs3_phiNκ_smooth`, `bcs3_phiNκ_positive`,
  `bcs3_reading_pos` (readings in charts with invertible differential are positive);
* `bcs3_bg_conv`: for a FIXED core chart `c`, `ρ(x_n)⁻³(Ψ_n ∘ c)^*φ → c^*phiNκ κl` in `C¹` on `B(0,1/4)`
  (from `S.charts`, `bcsb_core_bridge`, `κ_n → κl`);
* `bcs3_formNorm_limit` (generic; the tail of `bfA_limit`);
* `bcs3_limit_decay` (chart `c_q`, `p = 0`), `bcs3_limit_nonzero` (FIXED chart `c_{(0,yl)}` at points
  `p_n → 0` with `c(p_n) = (0, y₀ n)`: this replaces the uniformity over moving chart centres);
* `core_limit_props'` (same statement as `core_limit_props`) from the two lemmas.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set

namespace EinsteinSmallDiameter
namespace Existence

open Models Construction

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

/-- **Lemma.** `phiNκ κ = phiNκ 0 + κ² (phiNκ 1 − phiNκ 0)` pointwise. Proof: unfold `phiNκ`,
`Finset.smul_sum`, `smul_smul`, `one_pow`, `zero_pow`; `abel`/`module`. -/
theorem bcs3_phiNκ_eq (Y : CoreY) (κ : ℝ) (p : E3 × Y.ah.Y) :
    phiNκ Y κ p = phiNκ Y 0 p + (κ ^ 2) • (phiNκ Y 1 p - phiNκ Y 0 p) := by
  exact bcs3a_eq Y κ p

/-- **Lemma.** `phiNκ κ` is a smooth form. Proof: as `CoreStep1Aux.phiN_smooth'`
(`TauCeti.IsSmoothForm.add`, `.wedge`, `.sum`, constant multiples; `dxN_smooth`, `WN_smooth`; import
`CoreStep1Aux` if needed). -/
theorem bcs3_phiNκ_smooth (Y : CoreY) (κ : ℝ) : TauCeti.IsSmoothForm 𝓘₇ ∞ (phiNκ Y κ) := by
  exact bcs3a_smooth Y κ

/-- **Lemma.** For `κ ≠ 0`, `phiNκ κ` is positive everywhere. Proof: `phiNκ κ p` is the
pull-back of `phiN p` by the linear automorphism `A_κ = e37 ∘ (id × κ·id) ∘ e37⁻¹` of `T_p = E7` (the
`E3`-coordinates of `dxN` are unchanged, `WN` is a 2-form in the `E4`-coordinates: `dxN_apply`,
`WN_apply` in `CoreModelForm.lean`), and `IsPositive (pullAlt A w)` for an automorphism `A` and positive
`w` (definition of `IsPositive`, `pullAlt_comp`); `phiN_positive`. Alternatively copy the proof of
`phiN_positive` with the coordinates scaled. -/
theorem bcs3_phiNκ_positive (Y : CoreY) {κ : ℝ} (hκ : κ ≠ 0) (p : E3 × Y.ah.Y) :
    IsPositive (phiNκ Y κ p) := by
  exact bcs3a_positive Y hκ p

/-- **Lemma.** The reading of `phiNκ κ` (`κ ≠ 0`) in a map with invertible differential at `p` is
positive at `p`. Proof: `chartReading c ω p = pullAlt (mfderiv c p) (ω (c p))`, `IsInvertible` gives an
equivalence `e`, and `IsPositive (pullAlt e w)` for positive `w` (`pullAlt_comp`); `bcs3_phiNκ_positive`. -/
theorem bcs3_reading_pos (Y : CoreY) {κ : ℝ} (hκ : κ ≠ 0) {c : E7 → E3 × Y.ah.Y} {p : E7}
    (hc : (mfderiv 𝓘₇ 𝓘₇ c p).IsInvertible) : IsPositive (chartReading c (phiNκ Y κ) p) := by
  exact bcs3a_reading_pos Y hκ hc

/-- **Lemma (background readings converge in a fixed chart).** Along `φs` with `κ_n → κl`, for a
fixed chart `(t₀, y)`: `ρ(x_n)⁻³ (Ψ_n ∘ c)^*φ → c^*(phiNκ κl)` with first derivatives, uniformly on
`B(0, 1/4)`. Proof: eventually `S.charts` applies (`bcs1_eventually_inside`) and gives
`holderENormOn 1 α (ball 0 (1/2)) (ρ⁻³Φ^*φ − coreReading (m n) y) ≤ ε_n`, hence sup bounds of the
difference and of its derivative (`bfA_ofReal_norm_le_holder'`, `be_norm_le_holderENormOn_one`-type
lemma for the derivative, `fderiv_sub`); `coreReading (m n) y = chartReading c (phiNκ κ_n)`
(`bcsb_core_bridge` with `t₀`, after rewriting `(S.m n).chartY = chartY` by `S.hY`); by
`bcs3_phiNκ_eq` and linearity of `chartReading` in the form, `chartReading c (phiNκ κ_n) −
chartReading c (phiNκ κl) = (κ_n² − κl²) • chartReading c (phiNκ 1 − phiNκ 0)`, whose value and
derivative are bounded on `closedBall 0 (1/4)` (`C¹`: `contDiff_chartReading` with
`bcs1_coreChart_smooth`, `bcs3_phiNκ_smooth`; compactness). -/
theorem bcs3_bg_conv (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : CoreSeq H i x) {φs : ℕ → ℕ} (hφs : StrictMono φs) {κl : ℝ}
    (hκ : Tendsto (fun n => (S.m (φs n)).κ) atTop (𝓝 κl)) (t₀ : EuclideanSpace ℝ (Fin 3))
    (y : H.Yc.ah.Y) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ p ∈ ball (0 : E7) (1 / 4),
      ‖((D (i (φs n))).ρ (x (φs n)))⁻¹ ^ 3 • chartReading
          (fun q => S.Ψ (φs n) (t₀ + tProj q) (H.models.chartY y (wProj q))) (D (i (φs n))).φ p -
        chartReading (coreChart H.models.chartY t₀ y) (phiNκ H.Yc κl) p‖ ≤ ε ∧
      ‖fderiv ℝ (fun q => ((D (i (φs n))).ρ (x (φs n)))⁻¹ ^ 3 • chartReading
          (fun q => S.Ψ (φs n) (t₀ + tProj q) (H.models.chartY y (wProj q))) (D (i (φs n))).φ q) p -
        fderiv ℝ (chartReading (coreChart H.models.chartY t₀ y) (phiNκ H.Yc κl)) p‖ ≤ ε := by
  exact bcs3c_bg_conv H hi S hφs hκ t₀ y

/-- **Lemma (generic limit of the weighted pointwise norm).** If the background readings
`ρ(x_n)⁻³ Φ_n^*φ (p_n)` converge to a positive `P` and the rescaled readings of `η_n` at `p_n` converge
to `v`, then `w(x_n)⁻¹ |η_n(Φ_n p_n)|_{φ}` converges to `|v|_P`.
Proof: the tail of `bfA_limit` (`BlowupFlat.lean`) verbatim: eventually positive backgrounds
(openness of positivity around `P`: `bfA_equiv_of_pos`/`Assembly.exists_frame_bound` transported by the
frame of `P`, or `bfA_localFrame`), `bfA_reading_formNorm`, `bfA_continuousOn_formNorm`,
`abs_of_pos` for `w⁻¹ > 0` (`bfA_w_pos`). -/
theorem bcs3_formNorm_limit {Dn : ℕ → G2Datum} (δ : ℝ) (xn : ∀ n, (Dn n).M)
    (Φ : ∀ n, E7 → (Dn n).M) (pn : ℕ → E7) (η : ∀ n, TauCeti.RoughForm 𝓘₇ (Dn n).M ℝ 3)
    {P v : Alt 3} (hP : IsPositive P)
    (h1 : Tendsto (fun n => ((Dn n).ρ (xn n))⁻¹ ^ 3 • chartReading (Φ n) (Dn n).φ (pn n)) atTop
      (𝓝 P))
    (h2 : Tendsto (fun n => rescRead (Dn n) δ (xn n) (Φ n) (η n) (pn n)) atTop (𝓝 v)) :
    Tendsto (fun n => ((Dn n).w δ (xn n))⁻¹ * formNorm ((Dn n).φ (Φ n (pn n))) (η n (Φ n (pn n))))
      atTop (𝓝 (formNorm P v)) := by
  exact bcs3b_formNorm_limit δ xn Φ pn η hP h1 h2

/-- **Lemma (decay of the core limit).** Under `CoreReadConv`, for every `q`:
`|ζ(q)|_{phiNκ κl} ≤ C₀^{3/2} (κl max(r(q.2), 1))^δ`.
Proof (as `bfA_bound`): chart `c = c_q`, `p = 0`, `Φ_n = Ψ_{φs n} ∘ c`. `bcs3_formNorm_limit` with
`h1` from `bcs3_bg_conv` at `p = 0` (`P = c^*phiNκ κl (0)`, positive by `bcs3_reading_pos`,
`bcs1_coreChart_zero`) and `h2` from `hconv` at `p = 0`; naturality
`formNorm (c^*phiNκ (0)) (c^*ζ (0)) = formNorm (phiNκ q) (ζ q)` (`bfA_formNorm_natural` with the
equivalence of `mfderiv c 0`, `c 0 = q`). Bound along the sequence: `bfA_sup_bound` (`F.bound`) and
`bfA_w_ratio`: the term is `≤ C₀^{3/2} (ρ(Φ_n 0)/ρ(x_n))^δ`; the ratio tends to `κl max(r(q.2),1) > 0`
(weight clause of `S.charts` at `p = 0`, `chartY_zero`, `κ_n → κl`, `ε_{i n} → 0`), and `t ↦ t^δ` is
continuous at positive `t` (`Real.continuousAt_rpow_const`); `le_of_tendsto'`. -/
theorem bcs3_limit_decay (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : CoreSeq H i x) (F : ContraForms H i x) {φs : ℕ → ℕ}
    (hφs : StrictMono φs) {κl : ℝ} (hκl : S.t ≤ κl) {yl : H.Yc.ah.Y}
    {ζ : TauCeti.RoughForm 𝓘₇ (E3 × H.Yc.ah.Y) ℝ 3} (hζ : TauCeti.IsSmoothForm 𝓘₇ 1 ζ)
    (hconv : CoreReadConv S F φs ζ κl yl) (q : E3 × H.Yc.ah.Y) :
    formNorm (phiNκ H.Yc κl q) (ζ q) ≤
      H.G.C₀ ^ (((3 : ℕ) : ℝ) / 2) * (κl * max (H.Yc.ah.r q.2) 1) ^ δ := by
  exact bcs3d_limit_decay H hi S F hφs hκl hζ hconv q

/-- **Lemma (non-vanishing of the core limit).** Under `CoreReadConv`, `ζ(0, yl) ≠ 0`.
Proof: FIXED chart `c = c_{(0,yl)}`. Since `y₀ (φs n) → yl`, `bcs1_centred_open` at `q = (0, yl)` gives,
for every `r ∈ (0, r₀]`, eventually a point `p ∈ B(0, r)` with `c p = (0, y₀ (φs n))`; choose such `p_n`
with `p_n → 0` (for each `m` an index `N_m` from which radius `r₀/(m+1)` works; standard choice).
Then `Φ_n(p_n) = Ψ_{φs n}(0, y₀ (φs n)) = x (φs n)` (`S.charts`: `Ψ 0 y₀ = x`). Apply
`bcs3_formNorm_limit` with `pn = p_n`: `h1` from `bcs3_bg_conv` (uniform on `B(0,1/4)`) and continuity
of `c^*phiNκ κl` at `0`; `h2` from `hconv` (uniform on `closedBall 0 (1/8)`) and continuity of `c^*ζ` at
`0` (`contDiff_chartReading` pattern, `hζ`). The sequence is `≥ F.c > 0` (`F.hx`), so
`formNorm P (c^*ζ (0)) ≥ F.c > 0` and `c^*ζ (0) ≠ 0` (`formNorm P 0 = 0`), hence `ζ (c 0) ≠ 0`,
`c 0 = (0, yl)` (`bcs1_coreChart_zero`). -/
theorem bcs3_limit_nonzero (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : CoreSeq H i x) (F : ContraForms H i x) {φs : ℕ → ℕ}
    (hφs : StrictMono φs) {κl : ℝ} (hκl : S.t ≤ κl) {yl : H.Yc.ah.Y}
    {ζ : TauCeti.RoughForm 𝓘₇ (E3 × H.Yc.ah.Y) ℝ 3} (hζ : TauCeti.IsSmoothForm 𝓘₇ 1 ζ)
    (hconv : CoreReadConv S F φs ζ κl yl) : ζ ((0 : E3), yl) ≠ 0 := by
  exact bcs3d_limit_nonzero H hi S F hφs hκl hζ hconv

/-- **`core_limit_props` from the lemmas of this file** (same statement). -/
theorem core_limit_props' (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : CoreSeq H i x) (F : ContraForms H i x) {φs : ℕ → ℕ}
    (hφs : StrictMono φs) {κl : ℝ} (hκl : S.t ≤ κl) {yl : H.Yc.ah.Y}
    {ζ : TauCeti.RoughForm 𝓘₇ (E3 × H.Yc.ah.Y) ℝ 3} (hζ : TauCeti.IsSmoothForm 𝓘₇ 1 ζ)
    (hconv : CoreReadConv S F φs ζ κl yl) :
    ∃ C : ℝ, (∀ p, formNorm (phiNκ H.Yc κl p) (ζ p) ≤ C * (κl * max (H.Yc.ah.r p.2) 1) ^ δ) ∧
      ∃ p, ζ p ≠ 0 :=
  ⟨_, fun q => bcs3_limit_decay H hi S F hφs hκl hζ hconv q,
    ⟨_, bcs3_limit_nonzero H hi S F hφs hκl hζ hconv⟩⟩

end Existence
end EinsteinSmallDiameter
