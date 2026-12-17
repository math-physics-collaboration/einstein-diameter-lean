import EinsteinSmallDiameter.Existence.BlowupPairFlatAux1

/-!
# Helpers of `BlowupPairFlat.lean` (2)

* `bpf_dhat_const`: `𝔻̂` of constant forms vanishes (`symBDH w 0 = 0`);
* `bpf_jet_coord`, `bpf_jet_coord'`, `bpf_jet_coord_const`, `bpf_coord_conv`, `bpf_bg_jets`,
  `bpf_limit_eventual`, `bpf_limit_abstract`: continuity of `𝔻̂` in the 1-jets (via `pcs_jet`,
  `pcs_symbols`), the abstract convergence used for `pf_dhat_tendsto_limit`;
* `bpfDiag`, `bpf_table`: the flat limit solves the table system for `(V, c·u)` (via `pcs_jet`,
  `pcs_bridge`);
* `bpf_pairCoef_scale`, `bpf_pairCoef_zero_iff`, `bpf_tlu_comp`: bookkeeping for the assembly.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set
namespace EinsteinSmallDiameter
namespace Existence
open Models Construction G2
local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "V8" => EuclideanSpace ℝ (Fin 8)

theorem bpf_mext_const {k : ℕ} (c : Alt k) (p : E7) :
    atPoint (k := k + 1) (TauCeti.mextDeriv (M := E7) (fun _ : E7 => c)) p = 0 := by
  rw [be_at_mext (k := k) (fun _ : E7 => c) p]
  unfold extDeriv
  simp
  exact map_zero _

theorem bpfR_zero (w : Alt 3) (Z : E7) : bpfR w 0 Z = 0 := by
  have h := bpfR_smul w 0 0 Z
  rw [smul_zero, zero_mul] at h
  exact h

set_option maxRecDepth 100000 in
theorem bpf_muGen_const (bg : TauCeti.RoughForm 𝓘₇ E7 ℝ 3) (w : Alt 3) (hbg : bg = fun _ => w)
    (X : (x : E7) → TangentSpace 𝓘₇ x) (X0 : E7) (hX : X = fun _ => X0) (t : E7 → ℝ) (t0 : ℝ)
    (ht : t = fun _ => t0) (p : E7) : atPoint (k := 4) (muGen bg X t) p = 0 := by
  have hc : (TauCeti.RoughForm.interior X (fun y => (Theta (bg y) : Alt 4)) + fun y => t y • bg y) =
      (fun _ : E7 => ((Theta w).curryLeft X0 + t0 • w : Alt 3)) := by
    subst hbg hX ht
    funext y
    rfl
  have := congrArg (fun m => atPoint (k := 4) m p) (bpf_muGen_eq bg X t)
  refine this.trans ?_
  show atPoint (k := 4) (TauCeti.mextDeriv (TauCeti.RoughForm.interior X (fun y => (Theta (bg y) : Alt 4)) +
      fun y => t y • bg y)) p = 0
  rw [hc]
  exact bpf_mext_const _ p

set_option maxRecDepth 100000 in
theorem bpf_dhat_const (w : Alt 3) (a : Alt 1) (b : Alt 0) (p : E7) :
    dhatComp (M := E7) (fun _ => w) (fun _ => a) (fun _ => b) p = 0 := by
  refine Prod.ext ?_ ?_
  · have hmu := bpf_muGen_const (fun _ : E7 => w) w rfl
      (fun y => pcSharp (atPoint (k := 3) (fun _ : E7 => w) y) (atPoint (k := 1) (fun _ : E7 => a) y))
      (pcSharp w a) rfl (fun y => atPoint (k := 0) (fun _ : E7 => b) y ![]) (b ![]) rfl p
    show atPoint (k := 1) (diracForm (fun _ : E7 => w) _ _) p = 0
    have h1 : atPoint (k := 1) (diracForm (fun _ : E7 => w)
        (fun y => pcSharp (atPoint (k := 3) (fun _ : E7 => w) y) (atPoint (k := 1) (fun _ : E7 => a) y))
        (fun y => atPoint (k := 0) (fun _ : E7 => b) y ![])) p =
        basisForm (bpfR w (atPoint (k := 4) (muGen (fun _ : E7 => w)
        (fun y => pcSharp (atPoint (k := 3) (fun _ : E7 => w) y) (atPoint (k := 1) (fun _ : E7 => a) y))
        (fun y => atPoint (k := 0) (fun _ : E7 => b) y ![])) p)) := rfl
    refine h1.trans ((congrArg (fun m => basisForm (bpfR w m)) hmu).trans ?_)
    have : bpfR w 0 = fun _ => 0 := funext (bpfR_zero w)
    show basisForm (bpfR w 0) = 0
    rw [this]
    simp [basisForm]
  · show atPoint (k := 0) (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 (fun _ : E7 => w) (fun _ : E7 => a))) p = 0
    ext m
    have hz : codiff1 (M := E7) (fun _ => w) (fun _ => a) p = 0 := by
      unfold codiff1
      have hc : (fun y : E7 => starφ ((fun _ : E7 => w) y) one_add_six ((fun _ : E7 => a) y)) =
          (fun _ : E7 => starφ w one_add_six a) := rfl
      rw [hc, bpf_mext_const]
      have h0 : starφ w seven_add_zero (0 : Alt 7) = 0 := by
        simpa using slv_starφ_smul w seven_add_zero 0 (0 : Alt 7)
      rw [h0]
      simp
    simp [TauCeti.RoughForm.ofFunction, atPoint, hz]
    first | rfl | simp



theorem bpf_tendsto_of_eps {E : Type*} [NormedAddCommGroup E] {f : ℕ → E} {g : E}
    (h : ∀ e > 0, ∀ᶠ n in atTop, ‖f n - g‖ ≤ e) : Tendsto f atTop (𝓝 g) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩)
  · exact Eventually.of_forall fun n => lt_of_lt_of_le ha (norm_nonneg _)
  · exact (h (a / 2) (half_pos ha)).mono fun n hn => by linarith

theorem bpf_tendsto_clm {k : ℕ} {f : ℕ → E7 →L[ℝ] Alt k} {g : E7 →L[ℝ] Alt k}
    (h : ∀ e > 0, ∀ᶠ n in atTop, ‖f n - g‖ ≤ e) : Tendsto f atTop (𝓝 g) := by
  have key : Tendsto (fun n => ‖f n - g‖) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · exact Eventually.of_forall fun n => lt_of_lt_of_le ha (ContinuousLinearMap.opNorm_nonneg _)
    · exact (h (a / 2) (half_pos ha)).mono fun n hn => by linarith
  exact (@tendsto_iff_norm_sub_tendsto_zero ℕ (E7 →L[ℝ] Alt k) _ f atTop g).2 key

/-- chart reading of a smooth form is `C²` (copy of `contDiff_chartReading`). -/
theorem bpf_contDiff_chartReading {M : Type} [TopologicalSpace M] [ChartedSpace E7 M]
    [IsManifold 𝓘₇ ∞ M] {k : ℕ} (Φ : E7 → M) (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ)
    (u : TauCeti.RoughForm 𝓘₇ M ℝ k) (hu : TauCeti.IsSmoothForm 𝓘₇ ∞ u) :
    ContDiff ℝ 2 (chartReading Φ u) := by
  have hpull : TauCeti.IsSmoothForm 𝓘₇ 2 (TauCeti.mpullback 𝓘₇ 𝓘₇ Φ u) :=
    (hu.of_le (by simp)).mpullback (hΦ.of_le (by simp))
  have hmp : TauCeti.mpullback 𝓘₇ 𝓘₇ Φ u = chartReading Φ u := by
    funext q; ext v; exact TauCeti.mpullback_apply _ _ q v
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  have h := hpull.contDiffWithinAt_inChartAt_self z
  rw [hmp] at h
  have : TauCeti.RoughForm.inChartAt (I := 𝓘₇) (M := E7) (F := ℝ) (k := k)
      (chartReading Φ u) z = chartReading Φ u := by
    funext w; exact model_inChartAt_k (chartReading Φ u) z w
  rw [this] at h
  simp at h
  exact contDiffWithinAt_univ.1 h

section Lim
variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

theorem bpf_conv_pt {H : L2Hyps D α δ} {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M} (S : FlatSeq H i x)
    {φs : ℕ → ℕ} {L : Set E7} {k : ℕ} {η : ∀ n, TauCeti.RoughForm 𝓘₇ (D (i n)).M ℝ k}
    {Vf : E7 → Alt k} (hV : FlatReadConvK S η φs L Vf) {y : E7} (hy : y ∈ Lᶜ)
    (hev : ∀ᶠ n in atTop, y ∈ (S.m (φs n)).Adm (S.R (φs n)) ∧ 0 < (S.m (φs n)).rad y) :
    Tendsto (fun n => rescReadK (D (i (φs n))) δ (x (φs n)) k (S.Ψ (φs n) y) (η (φs n)) y)
      atTop (𝓝 (Vf y)) ∧
    Tendsto (fun n => fderiv ℝ (rescReadK (D (i (φs n))) δ (x (φs n)) k (S.Ψ (φs n) y) (η (φs n))) y)
      atTop (𝓝 (fderiv ℝ Vf y)) := by
  have hz : ∀ e > 0, ∀ᶠ n in atTop,
      ‖rescReadK (D (i (φs n))) δ (x (φs n)) k (S.Ψ (φs n) y) (η (φs n)) y - Vf y‖ ≤ e ∧
      ‖fderiv ℝ (rescReadK (D (i (φs n))) δ (x (φs n)) k (S.Ψ (φs n) y) (η (φs n))) y -
        fderiv ℝ Vf y‖ ≤ e := by
    intro e he
    filter_upwards [hV {y} isCompact_singleton (singleton_subset_iff.2 hy) e he, hev] with n hc hn
    exact hc y hn.1 y ⟨mem_ball_self (half_pos hn.2), rfl⟩
  exact ⟨bpf_tendsto_of_eps fun e he => (hz e he).mono fun n h => h.1,
    bpf_tendsto_clm fun e he => (hz e he).mono fun n h => h.2⟩

end Lim


theorem bpf_coord_jet (symA : Alt 3 → Fin 7 → (V8 →L[ℝ] V8))
    (symB : Alt 3 → (E7 →L[ℝ] Alt 3) → (V8 →L[ℝ] V8))
    (hA : ∀ w, IsPositive w → ∀ j x, symA w j (pcCoord x) = pcCoord (symDH w j x))
    (hB : ∀ w, IsPositive w → ∀ L x, symB w L (pcCoord x) = pcCoord (symBDH w L x))
    {w : Alt 3} (hw : IsPositive w) (L : E7 →L[ℝ] Alt 3) (X : Fin 7 → Alt 1 × Alt 0) (Y : Alt 1 × Alt 0) :
    pcCoord (∑ j, symDH w j (X j) + symBDH w L Y) =
      ∑ j, symA w j (pcCoord (X j)) + symB w L (pcCoord Y) := by
  rw [map_add, map_sum, hB w hw]
  congr 1
  exact Finset.sum_congr rfl fun j _ => (hA w hw j _).symm


set_option maxHeartbeats 800000 in
set_option maxRecDepth 100000 in
theorem bpf_jet_coord_const (symA : Alt 3 → Fin 7 → (V8 →L[ℝ] V8))
    (symB : Alt 3 → (E7 →L[ℝ] Alt 3) → (V8 →L[ℝ] V8))
    (hA : ∀ w, IsPositive w → ∀ j x, symA w j (pcCoord x) = pcCoord (symDH w j x))
    (hB : ∀ w, IsPositive w → ∀ L x, symB w L (pcCoord x) = pcCoord (symBDH w L x))
    {L : Set E7} (hL : IsClosed L) (Vf : E7 → Alt 1) (uf : E7 → Alt 0)
    (hV1 : ContDiffOn ℝ 1 Vf Lᶜ) (hu1 : ContDiffOn ℝ 1 uf Lᶜ) {y : E7} (hy : y ∈ Lᶜ) :
    pcCoord (dhatComp (M := E7) (fun _ => stdPhi) (fun p => Vf p) (fun p => uf p) y) =
      ∑ j, symA stdPhi j (pcCoord (fderiv ℝ Vf y (EuclideanSpace.single j 1),
        fderiv ℝ uf y (EuclideanSpace.single j 1))) + symB stdPhi 0 (pcCoord (Vf y, uf y)) := by
  have hpos0 : IsPositive (stdPhi : Alt 3) := ⟨ContinuousLinearEquiv.refl ℝ E7, by ext v; rfl⟩
  have hlim := pcs_jet (U := Lᶜ) hL.isOpen_compl (fun _ => stdPhi) (fun p => Vf p) (fun p => uf p)
    contDiffOn_const (fun _ _ => hpos0) hV1 hu1 hy
  have hlim' : dhatComp (M := E7) (fun _ => stdPhi) (fun p => Vf p) (fun p => uf p) y =
      ∑ j, symDH stdPhi j (fderiv ℝ Vf y (EuclideanSpace.single j 1),
        fderiv ℝ uf y (EuclideanSpace.single j 1)) +
        symBDH stdPhi (fderiv ℝ (fun _ : E7 => (stdPhi : Alt 3)) y) (Vf y, uf y) := hlim
  have e0 : fderiv ℝ (fun _ : E7 => (stdPhi : Alt 3)) y = 0 := fderiv_const_apply _
  have hlim'' := hlim'.trans (congrArg (fun L : E7 →L[ℝ] Alt 3 => ∑ j, symDH stdPhi j
    (fderiv ℝ Vf y (EuclideanSpace.single j 1), fderiv ℝ uf y (EuclideanSpace.single j 1)) +
    symBDH stdPhi L (Vf y, uf y)) e0)
  refine (congrArg pcCoord hlim'').trans ?_
  exact bpf_coord_jet symA symB hA hB hpos0 0
    (fun j => (fderiv ℝ Vf y (EuclideanSpace.single j 1), fderiv ℝ uf y (EuclideanSpace.single j 1)))
    (Vf y, uf y)

theorem bpf_jet_coord (symA : Alt 3 → Fin 7 → (V8 →L[ℝ] V8))
    (symB : Alt 3 → (E7 →L[ℝ] Alt 3) → (V8 →L[ℝ] V8))
    (hA : ∀ w, IsPositive w → ∀ j x, symA w j (pcCoord x) = pcCoord (symDH w j x))
    (hB : ∀ w, IsPositive w → ∀ L x, symB w L (pcCoord x) = pcCoord (symBDH w L x))
    (bg : TauCeti.RoughForm 𝓘₇ E7 ℝ 3) (v : TauCeti.RoughForm 𝓘₇ E7 ℝ 1)
    (f : TauCeti.RoughForm 𝓘₇ E7 ℝ 0)
    (hbg : ContDiff ℝ 2 (fun p : E7 => atPoint (k := 3) bg p))
    (hv : ContDiff ℝ 1 (fun p : E7 => atPoint (k := 1) v p))
    (hf : ContDiff ℝ 1 (fun p : E7 => atPoint (k := 0) f p)) (y : E7)
    (hp : IsPositive (atPoint (k := 3) bg y)) :
    pcCoord (dhatComp bg v f y) =
      ∑ j, symA (atPoint (k := 3) bg y) j
          (pcCoord (fderiv ℝ (fun q : E7 => atPoint (k := 1) v q) y (EuclideanSpace.single j 1),
            fderiv ℝ (fun q : E7 => atPoint (k := 0) f q) y (EuclideanSpace.single j 1))) +
        symB (atPoint (k := 3) bg y) (fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) y)
          (pcCoord (atPoint (k := 1) v y, atPoint (k := 0) f y)) := by
  have hj := pcs_jet (U := {p | IsPositive (atPoint (k := 3) bg p)})
    (isOpen_setOf_isPositive.preimage hbg.continuous) bg v f hbg.contDiffOn (fun p hp => hp)
    hv.contDiffOn hf.contDiffOn hp
  rw [hj]
  exact bpf_coord_jet symA symB hA hB hp _ _ _

set_option maxHeartbeats 800000 in
set_option maxRecDepth 100000 in
theorem bpf_jet_coord' (symA : Alt 3 → Fin 7 → (V8 →L[ℝ] V8))
    (symB : Alt 3 → (E7 →L[ℝ] Alt 3) → (V8 →L[ℝ] V8))
    (hA : ∀ w, IsPositive w → ∀ j x, symA w j (pcCoord x) = pcCoord (symDH w j x))
    (hB : ∀ w, IsPositive w → ∀ L x, symB w L (pcCoord x) = pcCoord (symBDH w L x))
    (bg : E7 → Alt 3) (v : E7 → Alt 1) (f : E7 → Alt 0)
    (hbg : ContDiff ℝ 2 bg) (hv : ContDiff ℝ 1 v) (hf : ContDiff ℝ 1 f) (y : E7)
    (hp : IsPositive (bg y)) :
    pcCoord (dhatComp (M := E7) bg v f y) =
      ∑ j, symA (bg y) j (pcCoord (fderiv ℝ v y (EuclideanSpace.single j 1),
            fderiv ℝ f y (EuclideanSpace.single j 1))) +
        symB (bg y) (fderiv ℝ bg y) (pcCoord (v y, f y)) :=
  bpf_jet_coord symA symB hA hB bg v f hbg hv hf y hp

theorem bpf_clm_apply_tendsto {α : Type*} {l : Filter α} {c : α → V8 →L[ℝ] V8} {u : α → V8}
    {c0 : V8 →L[ℝ] V8} {u0 : V8} (hc : Tendsto c l (𝓝 c0)) (hu : Tendsto u l (𝓝 u0)) :
    Tendsto (fun a => c a (u a)) l (𝓝 (c0 u0)) :=
  ((continuous_fst.clm_apply continuous_snd).tendsto (c0, u0)).comp (hc.prodMk_nhds hu)

theorem bpf_coord_conv (symA : Alt 3 → Fin 7 → (V8 →L[ℝ] V8))
    (symB : Alt 3 → (E7 →L[ℝ] Alt 3) → (V8 →L[ℝ] V8))
    (hAsm : ∀ j, ContDiffOn ℝ ∞ (fun w => symA w j) {w | IsPositive w})
    (hBsm : ContDiffOn ℝ ∞ (fun q : Alt 3 × (E7 →L[ℝ] Alt 3) => symB q.1 q.2)
      ({w | IsPositive w} ×ˢ univ))
    {bgn : ℕ → Alt 3} {Dn : ℕ → E7 →L[ℝ] Alt 3} {Xn : ℕ → Fin 7 → V8} {Yn : ℕ → V8}
    {X0 : Fin 7 → V8} {Y0 : V8}
    (h1 : Tendsto bgn atTop (𝓝 stdPhi)) (h3 : Tendsto Dn atTop (𝓝 0))
    (hX : ∀ j, Tendsto (fun n => Xn n j) atTop (𝓝 (X0 j))) (hY : Tendsto Yn atTop (𝓝 Y0)) :
    Tendsto (fun n => ∑ j, symA (bgn n) j (Xn n j) + symB (bgn n) (Dn n) (Yn n)) atTop
      (𝓝 (∑ j, symA stdPhi j (X0 j) + symB stdPhi 0 Y0)) := by
  have hpos0 : IsPositive (stdPhi : Alt 3) := ⟨ContinuousLinearEquiv.refl ℝ E7, by ext v; rfl⟩
  have hAc : ∀ j, ContinuousAt (fun w => symA w j) stdPhi := fun j =>
    ((hAsm j).continuousOn).continuousAt (isOpen_setOf_isPositive.mem_nhds hpos0)
  have hBc : ContinuousAt (fun q : Alt 3 × (E7 →L[ℝ] Alt 3) => symB q.1 q.2) (stdPhi, 0) :=
    (hBsm.continuousOn).continuousAt
      ((isOpen_setOf_isPositive.prod isOpen_univ).mem_nhds ⟨hpos0, mem_univ _⟩)
  refine Filter.Tendsto.add (tendsto_finsetSum _ fun j _ => ?_) ?_
  · exact bpf_clm_apply_tendsto ((hAc j).tendsto.comp h1) (hX j)
  · exact bpf_clm_apply_tendsto (hBc.tendsto.comp (h1.prodMk_nhds h3)) hY

section Lim2
variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

set_option maxHeartbeats 800000 in
theorem bpf_bg_jets (H : L2Hyps D α δ) {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M} (S : FlatSeq H i x)
    {φs : ℕ → ℕ} (hφs : StrictMono φs) (y : E7)
    (hev' : ∀ᶠ n in atTop, y ∈ (S.m (φs n)).Adm (S.R (φs n)) ∧ 0 < (S.m (φs n)).rad y) :
    ∃ bg : ℕ → E7 → Alt 3, (bg = fun n q => ((D (i (φs n))).ρ (x (φs n)))⁻¹ ^ 3 •
      chartReading (S.Ψ (φs n) y) (D (i (φs n))).φ q) ∧ (∀ n, ContDiff ℝ 2 (bg n)) ∧
      Tendsto (fun n => bg n y) atTop (𝓝 stdPhi) ∧
      Tendsto (fun n => fderiv ℝ (bg n) y) atTop (𝓝 (0 : E7 →L[ℝ] Alt 3)) := by
  have hHe := S.he.comp hφs.tendsto_atTop
  obtain ⟨bg, hbg⟩ : ∃ bg : ℕ → E7 → Alt 3, bg = fun n q => ((D (i (φs n))).ρ (x (φs n)))⁻¹ ^ 3 •
    chartReading (S.Ψ (φs n) y) (D (i (φs n))).φ q := ⟨_, rfl⟩
  have hbgC : ∀ n, ContDiff ℝ 2 (bg n) := fun n => by
    rw [hbg]
    exact (bpf_contDiff_chartReading _ ((S.charts (φs n)).1 y) _ (D (i (φs n))).smooth).const_smul _
  -- background jets
  have hb : ∀ᶠ n in atTop, ‖bg n y - stdPhi‖ ≤ max (S.e (φs n)) 0 ∧
      ‖fderiv ℝ (bg n) y‖ ≤ max (S.e (φs n)) 0 := by
    filter_upwards [hev'] with n hn
    obtain ⟨hadm, hr⟩ := hn
    obtain ⟨-, h2, -⟩ := S.charts (φs n)
    have hB : holderENormOn 1 α (ball y ((S.m (φs n)).rad y)) (fun p => bg n p - stdPhi) ≤
        ENNReal.ofReal (S.e (φs n)) := by rw [hbg]; exact (h2 y hadm).1
    have hyb : y ∈ ball y ((S.m (φs n)).rad y) := mem_ball_self hr
    have e1 : fderiv ℝ (fun p => bg n p - stdPhi) y = fderiv ℝ (bg n) y := fderiv_sub_const _
    refine ⟨be_ofReal_le_max ((be_norm_le_holderENormOn_one (α := α)
      (fun p => bg n p - stdPhi) hyb).trans hB), ?_⟩
    have := be_ofReal_le_max ((be_norm_fderiv_le_holderENormOn_one (α := α)
      (fun p => bg n p - stdPhi) hyb).trans hB)
    rwa [e1] at this
  have hmax : Tendsto (fun n => max (S.e (φs n)) 0) atTop (𝓝 0) := by
    simpa using hHe.max (tendsto_const_nhds (x := (0 : ℝ)))
  have h1 : Tendsto (fun n => bg n y) atTop (𝓝 stdPhi) :=
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hb.mono fun n h => h.1) hmax)
  have h3 : Tendsto (fun n => fderiv ℝ (bg n) y) atTop (𝓝 (0 : E7 →L[ℝ] Alt 3)) := by
    refine bpf_tendsto_clm fun e he => ?_
    filter_upwards [hb, hmax.eventually (Iio_mem_nhds he)] with n h1 h2
    have e1 : fderiv ℝ (bg n) y - 0 = fderiv ℝ (bg n) y := by ext v; simp
    rw [e1]
    exact h1.2.trans h2.le
  exact ⟨bg, hbg, hbgC, h1, h3⟩


theorem bpf_X_tendsto {zv : ℕ → E7 → Alt 1} {zf : ℕ → E7 → Alt 0} {Vf : E7 → Alt 1} {uf : E7 → Alt 0}
    {y : E7} (hv2 : Tendsto (fun n => fderiv ℝ (zv n) y) atTop (𝓝 (fderiv ℝ Vf y)))
    (hf2 : Tendsto (fun n => fderiv ℝ (zf n) y) atTop (𝓝 (fderiv ℝ uf y))) (j : Fin 7) :
    Tendsto (fun n => pcCoord (fderiv ℝ (zv n) y (EuclideanSpace.single j 1),
      fderiv ℝ (zf n) y (EuclideanSpace.single j 1))) atTop
      (𝓝 (pcCoord (fderiv ℝ Vf y (EuclideanSpace.single j 1), fderiv ℝ uf y (EuclideanSpace.single j 1)))) :=
  (pcCoord.continuous.tendsto _).comp
    ((((ContinuousLinearMap.apply ℝ (Alt 1) (EuclideanSpace.single j 1 : E7)).continuous.tendsto _).comp
      hv2).prodMk_nhds
      (((ContinuousLinearMap.apply ℝ (Alt 0) (EuclideanSpace.single j 1 : E7)).continuous.tendsto _).comp hf2))

set_option maxHeartbeats 800000 in
set_option maxRecDepth 100000 in
theorem bpf_limit_eventual (symA : Alt 3 → Fin 7 → (V8 →L[ℝ] V8))
    (symB : Alt 3 → (E7 →L[ℝ] Alt 3) → (V8 →L[ℝ] V8))
    (hAeq : ∀ w, IsPositive w → ∀ j x, symA w j (pcCoord x) = pcCoord (symDH w j x))
    (hBeq : ∀ w, IsPositive w → ∀ L x, symB w L (pcCoord x) = pcCoord (symBDH w L x))
    (y : E7) (bg : ℕ → E7 → Alt 3) (zv : ℕ → E7 → Alt 1) (zf : ℕ → E7 → Alt 0)
    (hbgC : ∀ n, ContDiff ℝ 2 (bg n)) (hzvC : ∀ n, ContDiff ℝ 1 (zv n)) (hzfC : ∀ n, ContDiff ℝ 1 (zf n))
    (hposn : ∀ᶠ n in atTop, IsPositive (bg n y)) :
    ∀ᶠ n in atTop, (∑ j, symA (bg n y) j (pcCoord (fderiv ℝ (zv n) y (EuclideanSpace.single j 1),
        fderiv ℝ (zf n) y (EuclideanSpace.single j 1))) +
      symB (bg n y) (fderiv ℝ (bg n) y) (pcCoord (zv n y, zf n y))) =
      pcCoord (dhatComp (M := E7) (bg n) (zv n) (zf n) y) := by
  filter_upwards [hposn] with n hp
  exact (bpf_jet_coord' symA symB hAeq hBeq (bg n) (zv n) (zf n) (hbgC n) (hzvC n) (hzfC n) y hp).symm

set_option maxHeartbeats 800000 in
set_option maxRecDepth 100000 in
theorem bpf_limit_abstract (symA : Alt 3 → Fin 7 → (V8 →L[ℝ] V8))
    (symB : Alt 3 → (E7 →L[ℝ] Alt 3) → (V8 →L[ℝ] V8))
    (hAeq : ∀ w, IsPositive w → ∀ j x, symA w j (pcCoord x) = pcCoord (symDH w j x))
    (hBeq : ∀ w, IsPositive w → ∀ L x, symB w L (pcCoord x) = pcCoord (symBDH w L x))
    (hAsm : ∀ j, ContDiffOn ℝ ∞ (fun w => symA w j) {w | IsPositive w})
    (hBsm : ContDiffOn ℝ ∞ (fun q : Alt 3 × (E7 →L[ℝ] Alt 3) => symB q.1 q.2)
      ({w | IsPositive w} ×ˢ univ))
    {L : Set E7} (hL : IsClosed L) {Vf : E7 → Alt 1} {uf : E7 → Alt 0}
    (hV1 : ContDiffOn ℝ 1 Vf Lᶜ) (hu1 : ContDiffOn ℝ 1 uf Lᶜ) {y : E7} (hy : y ∈ Lᶜ)
    (bg : ℕ → E7 → Alt 3) (zv : ℕ → E7 → Alt 1) (zf : ℕ → E7 → Alt 0)
    (hbgC : ∀ n, ContDiff ℝ 2 (bg n)) (hzvC : ∀ n, ContDiff ℝ 1 (zv n)) (hzfC : ∀ n, ContDiff ℝ 1 (zf n))
    (h1 : Tendsto (fun n => bg n y) atTop (𝓝 stdPhi))
    (h3 : Tendsto (fun n => fderiv ℝ (bg n) y) atTop (𝓝 (0 : E7 →L[ℝ] Alt 3)))
    (hv1 : Tendsto (fun n => zv n y) atTop (𝓝 (Vf y)))
    (hf1 : Tendsto (fun n => zf n y) atTop (𝓝 (uf y)))
    (hv2 : Tendsto (fun n => fderiv ℝ (zv n) y) atTop (𝓝 (fderiv ℝ Vf y)))
    (hf2 : Tendsto (fun n => fderiv ℝ (zf n) y) atTop (𝓝 (fderiv ℝ uf y))) :
    Tendsto (fun n => dhatComp (M := E7) (bg n) (zv n) (zf n) y) atTop
      (𝓝 (dhatComp (M := E7) (fun _ => stdPhi) (fun p => Vf p) (fun p => uf p) y)) := by
  have hpos0 : IsPositive (stdPhi : Alt 3) := ⟨ContinuousLinearEquiv.refl ℝ E7, by ext v; rfl⟩
  have hposn : ∀ᶠ n in atTop, IsPositive (bg n y) :=
    h1.eventually (isOpen_setOf_isPositive.mem_nhds hpos0)
  have hY : Tendsto (fun n => pcCoord (zv n y, zf n y)) atTop (𝓝 (pcCoord (Vf y, uf y))) :=
    (pcCoord.continuous.tendsto _).comp (hv1.prodMk_nhds hf1)
  have hcoordT : Tendsto (fun n => ∑ j, symA (bg n y) j (pcCoord (fderiv ℝ (zv n) y
        (EuclideanSpace.single j 1), fderiv ℝ (zf n) y (EuclideanSpace.single j 1))) +
      symB (bg n y) (fderiv ℝ (bg n) y) (pcCoord (zv n y, zf n y))) atTop
      (𝓝 (∑ j, symA stdPhi j (pcCoord (fderiv ℝ Vf y (EuclideanSpace.single j 1),
        fderiv ℝ uf y (EuclideanSpace.single j 1))) + symB stdPhi 0 (pcCoord (Vf y, uf y)))) :=
    bpf_coord_conv symA symB hAsm hBsm h1 h3 (bpf_X_tendsto hv2 hf2) hY
  have hlimC := bpf_jet_coord_const symA symB hAeq hBeq hL Vf uf hV1 hu1 hy
  have hev := bpf_limit_eventual symA symB hAeq hBeq y bg zv zf hbgC hzvC hzfC hposn
  have hT : Tendsto (fun n => pcCoord (dhatComp (M := E7) (bg n) (zv n) (zf n) y)) atTop
      (𝓝 (pcCoord (dhatComp (M := E7) (fun _ => stdPhi) (fun p => Vf p) (fun p => uf p) y))) := by
    rw [hlimC]
    exact hcoordT.congr' hev
  have h := (pcCoord.symm.continuous.tendsto _).comp hT
  rw [ContinuousLinearEquiv.symm_apply_apply] at h
  exact h.congr (fun n => ContinuousLinearEquiv.symm_apply_apply pcCoord _)

end Lim2

/-- Diagonal scaling `diag(1,…,1,c)` of the coordinates of `ℝ⁸`. -/
noncomputable def bpfDiag (c : ℝ) : V8 →L[ℝ] V8 :=
  (Matrix.toEuclideanLin (Matrix.diagonal fun m : Fin 8 => if m.val < 7 then (1 : ℝ) else c)).toContinuousLinearMap

theorem bpfDiag_apply (c : ℝ) (v : V8) (m : Fin 8) :
    bpfDiag c v m = (if m.val < 7 then 1 else c) * v m := by
  unfold bpfDiag
  simp only [LinearMap.coe_toContinuousLinearMap']
  rw [Matrix.toLpLin_apply]
  simp [Matrix.mulVec_diagonal]

theorem bpf_pairCoef_eq (c : ℝ) (Vf : E7 → Alt 1) (uf : E7 → Alt 0) :
    pairCoef (fun p => vecOfAlt1 (Vf p)) (fun p => c * funOfAlt0 (uf p)) =
      fun p => bpfDiag c (pcCoord (Vf p, uf p)) := by
  funext p
  ext m
  rw [bpfDiag_apply, pcCoord_apply]
  unfold pairCoef
  by_cases h : m.val < 7
  · simp [h, bfD_coord_vecOfAlt1]
  · simp [h, funOfAlt0]

theorem bpf_fderiv_pairCoef (c : ℝ) {Vf : E7 → Alt 1} {uf : E7 → Alt 0} {y : E7}
    (hV : DifferentiableAt ℝ Vf y) (hu : DifferentiableAt ℝ uf y) (d : E7) :
    fderiv ℝ (pairCoef (fun p => vecOfAlt1 (Vf p)) (fun p => c * funOfAlt0 (uf p))) y d =
      bpfDiag c (pcCoord (fderiv ℝ Vf y d, fderiv ℝ uf y d)) := by
  rw [bpf_pairCoef_eq]
  have h := (((bpfDiag c).comp (pcCoord : (Alt 1 × Alt 0) →L[ℝ] V8)).hasFDerivAt).comp y
    (hV.hasFDerivAt.prodMk hu.hasFDerivAt)
  have e : fderiv ℝ (fun p => bpfDiag c (pcCoord (Vf p, uf p))) y =
      ((bpfDiag c).comp (pcCoord : (Alt 1 × Alt 0) →L[ℝ] V8)).comp ((fderiv ℝ Vf y).prod (fderiv ℝ uf y)) :=
    h.fderiv
  rw [e]
  rfl

theorem bpf_opA_apply (v : Fin 7 → ℝ) (w : V8) (m : Fin 8) :
    dhatTable.opA v w m = ∑ b, (∑ j, v j * (dhatSymbol j m b : ℝ)) * w b := by
  unfold DiracTable.opA
  simp only [LinearMap.coe_toContinuousLinearMap']
  rw [Matrix.toLpLin_apply]
  simp [Matrix.mulVec, dotProduct, dhatTable]

theorem bpf_symBDH_zero (w : Alt 3) (x : Alt 1 × Alt 0) : symBDH w 0 x = 0 := by
  unfold symBDH
  have e : (fun p : E7 => w + (0 : E7 →L[ℝ] Alt 3) p) = fun _ => w := by
    funext p; simp
  exact (congrArg (fun bgf => dhatComp (M := E7) bgf (fun _ => x.1) (fun _ => x.2) 0) e).trans
    (bpf_dhat_const w x.1 x.2 0)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 100000 in
theorem bpf_table : ∃ c : ℝ, c ≠ 0 ∧ ∀ (U : Set E7) (Vf : E7 → Alt 1) (uf : E7 → Alt 0),
    IsOpen U → ContDiffOn ℝ 1 Vf U → ContDiffOn ℝ 1 uf U →
    (∀ y ∈ U, dhatComp (M := E7) (fun _ => stdPhi) (fun p => Vf p) (fun p => uf p) y = 0) →
    ∀ y ∈ U, ∑ j, dhatTable.opA (Pi.single j 1)
      (fderiv ℝ (pairCoef (fun p => vecOfAlt1 (Vf p)) (fun p => c * funOfAlt0 (uf p))) y
        (EuclideanSpace.single j 1)) = 0 := by
  obtain ⟨a, b, c, ha, hb, hc, hbr⟩ := pcs_bridge
  refine ⟨c, hc, fun U Vf uf hU hV1 hu1 hz y hy => ?_⟩
  have hpos0 : IsPositive (stdPhi : Alt 3) := ⟨ContinuousLinearEquiv.refl ℝ E7, by ext v; rfl⟩
  have hjet := pcs_jet (U := U) hU (fun _ => stdPhi) (fun p => Vf p) (fun p => uf p)
    contDiffOn_const (fun _ _ => hpos0) hV1 hu1 hy
  have hz' := hz y hy
  have hjet' : (0 : Alt 1 × Alt 0) = ∑ j, symDH stdPhi j (fderiv ℝ Vf y (EuclideanSpace.single j 1),
        fderiv ℝ uf y (EuclideanSpace.single j 1)) +
        symBDH stdPhi (fderiv ℝ (fun _ : E7 => (stdPhi : Alt 3)) y) (Vf y, uf y) := by
    exact hz'.symm.trans hjet
  rw [fderiv_const_apply] at hjet'
  have hB0 : symBDH stdPhi (0 : E7 →L[ℝ] Alt 3) (Vf y, uf y) = 0 := bpf_symBDH_zero _ _
  rw [hB0, add_zero] at hjet'
  have hVd : DifferentiableAt ℝ Vf y := (hV1.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hy)
  have hud : DifferentiableAt ℝ uf y := (hu1.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hy)
  ext m
  have hm := congrArg (fun t => pcCoord t m) hjet'.symm
  simp only [map_sum, map_zero] at hm
  have hsumc : ∀ F : Fin 7 → V8, (∑ j, F j).ofLp m = ∑ j, (F j).ofLp m := fun F => by
    simp [WithLp.ofLp_sum, Finset.sum_apply]
  rw [hsumc] at hm ⊢
  have hG : ∀ j : Fin 7, (dhatTable.opA (Pi.single j 1)
      (fderiv ℝ (pairCoef (fun p => vecOfAlt1 (Vf p)) (fun p => c * funOfAlt0 (uf p))) y
        (EuclideanSpace.single j 1))).ofLp m =
      ∑ n, (dhatSymbol j m n : ℝ) * ((if n.val < 7 then 1 else c) *
        (pcCoord (fderiv ℝ Vf y (EuclideanSpace.single j 1), fderiv ℝ uf y (EuclideanSpace.single j 1))).ofLp n) := by
    intro j
    have e1 := bpf_fderiv_pairCoef c hVd hud (EuclideanSpace.single j 1 : E7)
    refine (congrArg (fun w : V8 => (dhatTable.opA (Pi.single j 1) w).ofLp m) e1).trans ?_
    rw [bpf_opA_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [bpfDiag_apply]
    have : ∑ j', (Pi.single j (1 : ℝ) : Fin 7 → ℝ) j' * (dhatSymbol j' m b : ℝ) = dhatSymbol j m b := by
      simp [Pi.single_apply]
    rw [this]
  simp only [hG]
  simp only [hbr] at hm
  rw [← Finset.mul_sum] at hm
  have hs : (if m.val < 7 then a else b) ≠ 0 := by split_ifs <;> assumption
  have := (mul_eq_zero.1 (hm.trans rfl)).resolve_left hs
  simpa using this


theorem bpf_tlu_comp {F : ℕ → E7 → ℝ} {f : E7 → ℝ} (h : TendstoLocallyUniformly F f atTop)
    (ψ : ℕ → ℕ) (hψ : Tendsto ψ atTop atTop) :
    TendstoLocallyUniformly (fun n => F (ψ n)) f atTop := by
  intro u hu x
  obtain ⟨t, ht, h'⟩ := h u hu x
  exact ⟨t, ht, hψ.eventually h'⟩

theorem bpf_pairCoef_scale (c : ℝ) (V : E7 → E7) (u : E7 → ℝ) (p : E7) :
    pairCoef V (fun q => c * u q) p = bpfDiag c (pairCoef V u p) := by
  ext m
  rw [bpfDiag_apply]
  unfold pairCoef
  by_cases h : m.val < 7
  · simp [h]
  · simp [h]

theorem bpf_pairCoef_zero_iff {V : E7 → E7} {u : E7 → ℝ} (h : pairCoef V u 0 = 0) :
    V 0 = 0 ∧ u 0 = 0 := by
  have h' : ∀ k : Fin 8, (pairCoef V u 0) k = 0 := fun k => by rw [h]; rfl
  refine ⟨E7.ext fun i => ?_, ?_⟩
  · have := h' ⟨i.val, by omega⟩
    simpa [pairCoef, i.isLt] using this
  · simpa [pairCoef] using h' 7



end Existence
end EinsteinSmallDiameter
