import EinsteinSmallDiameter.Existence.SpacesComplete
import EinsteinSmallDiameter.Existence.SpacesLeaves
import EinsteinSmallDiameter.Existence.SpacesFlat
import EinsteinSmallDiameter.Existence.SpacesNorm
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity

/-!
# The subspaces `X`, `𝔙`, `Y`, `W` and their norms

Each space is `ESub S N` for a submodule `S` of forms on
which the weighted norm `N` is finite; `ENormOn` gives the normed space and
`ESub.completeSpace` the completeness. The functionals `π_K` (in `Y`'s norm) and `∫u` (in `𝔙`'s
constraint) enter through abstract hypotheses (`hπ…`, `hI…`), instantiated in
`PackageSpaces.lean`.

No lemma in this file (completeness of `C^{1,α}_{δ;m}` is `exists_limit_one`, `SpacesComplete.lean`).
-/

open Metric Set Filter
open scoped NNReal ENNReal Manifold ContDiff Topology

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

namespace ScaleAtlas

variable {D : G2Datum} {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α)

theorem weightedNorm_zero_form {k : ℕ} (j : ℕ) (δ m : ℝ) :
    A.weightedNorm j δ m (0 : TauCeti.RoughForm 𝓘₇ D.M ℝ k) = 0 := by
  rw [weightedNorm_eq]
  refine le_antisymm (iSup_le fun x => ?_) bot_le
  have : A.scaledReading (0 : TauCeti.RoughForm 𝓘₇ D.M ℝ k) x = 0 := by
    funext p; simp [scaledReading, chartReading_zero]
  rw [this]
  have h0 : holderENormOn j α (ball 0 c₀) (0 : E7 → Alt k) = 0 := by
    unfold holderENormOn
    have hd : (ball (0 : E7) c₀).domRestrict (iteratedFDeriv ℝ j (0 : E7 → Alt k)) = 0 := by
      funext p; simp [Set.domRestrict]
    rw [hd, eHolderNorm_zero, add_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    refine le_antisymm (iSup₂_le fun p _ => ?_) bot_le
    simp only [nonpos_iff_eq_zero]
    have hz : iteratedFDeriv ℝ i (0 : E7 → Alt k) p = 0 := by
      rw [iteratedFDeriv_zero]; rfl
    rw [hz, ← ofReal_norm, norm_zero, ENNReal.ofReal_zero]
  rw [h0, mul_zero]

/-! ### `C^{0,α}_{δ;m}`: the space `W` and the components of `Y` -/

/-- Forms of finite `C^{0,α}_{δ;m}` norm. -/
def sub0 (k : ℕ) (δ m : ℝ) : Submodule ℝ (TauCeti.RoughForm 𝓘₇ D.M ℝ k) where
  carrier := {u | A.weightedNorm 0 δ m u ≠ ⊤}
  zero_mem' := by simp [weightedNorm_zero_form]
  add_mem' {u v} hu hv := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hu, hv⟩)
    (A.weightedNorm_zero_add_le δ m u v)
  smul_mem' c u hu := by
    show A.weightedNorm 0 δ m (c • u) ≠ ⊤
    rw [A.weightedNorm_zero_smul]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu

theorem enormOn_sub0 (hc₀ : 0 < c₀) (k : ℕ) (δ m : ℝ) :
    ENormOn (A.sub0 k δ m) (A.weightedNorm 0 δ m) where
  fin _ h := h
  add_le u _ v _ := A.weightedNorm_zero_add_le δ m u v
  smul c u _ := A.weightedNorm_zero_smul δ m c u
  eq_zero u _ h := A.eq_zero_of_weightedNorm_eq_zero hc₀ 0 δ m u h

/-! ### `C^{1,α}_{δ;m}` (`C¹` forms) -/

/-- `C¹` forms of finite `C^{1,α}_{δ;m}` norm. -/
def sub1 (k : ℕ) (δ m : ℝ) : Submodule ℝ (TauCeti.RoughForm 𝓘₇ D.M ℝ k) where
  carrier := {u | TauCeti.IsSmoothForm 𝓘₇ 1 u ∧ A.weightedNorm 1 δ m u ≠ ⊤}
  zero_mem' := ⟨TauCeti.IsSmoothForm.zero 1, by simp [weightedNorm_zero_form]⟩
  add_mem' {u v} hu hv := ⟨hu.1.add hv.1, ne_top_of_le_ne_top
    (ENNReal.add_ne_top.2 ⟨hu.2, hv.2⟩) (A.weightedNorm_one_add_le δ m u v hu.1 hv.1)⟩
  smul_mem' c u hu := ⟨hu.1.smul c, by
    show A.weightedNorm 1 δ m (c • u) ≠ ⊤
    rw [A.weightedNorm_one_smul δ m c u hu.1]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu.2⟩

theorem enormOn_sub1 (hc₀ : 0 < c₀) (k : ℕ) (δ m : ℝ) :
    ENormOn (A.sub1 k δ m) (A.weightedNorm 1 δ m) where
  fin _ h := h.2
  add_le u hu v hv := A.weightedNorm_one_add_le δ m u v hu.1 hv.1
  smul c u hu := A.weightedNorm_one_smul δ m c u hu.1
  eq_zero u _ h := A.eq_zero_of_weightedNorm_eq_zero hc₀ 1 δ m u h

/-- Cauchy sequences for `N` in a submodule, in the form used by `ESub.completeSpace`. -/
def IsNCauchy {E : Type*} [AddCommGroup E] (N : E → ℝ≥0∞) (u : ℕ → E) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ n₀, ∀ p ≥ n₀, ∀ n ≥ n₀, N (u p - u n) ≤ ε

/-- `W` is complete. -/
theorem complete_sub0 (hc₀ : 0 < c₀) (k : ℕ) (δ m : ℝ) (u : ℕ → TauCeti.RoughForm 𝓘₇ D.M ℝ k)
    (hu : ∀ n, u n ∈ A.sub0 k δ m) (hC : IsNCauchy (A.weightedNorm 0 δ m) u) :
    ∃ l ∈ A.sub0 k δ m, Tendsto (fun n => A.weightedNorm 0 δ m (l - u n)) atTop (𝓝 0) := by
  obtain ⟨l, hl, ht⟩ := A.exists_limit_zero hc₀ δ m u hu hC
  exact ⟨l, hl, ht⟩

/-! ### The slice `X` -/

theorem gaugeCondT_add (D : G2Datum) (η ζ : TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (hη : TauCeti.IsSmoothForm 𝓘₇ 1 η) (hζ : TauCeti.IsSmoothForm 𝓘₇ 1 ζ)
    (h₁ : GaugeCondT D.φ η) (h₂ : GaugeCondT D.φ ζ) : GaugeCondT D.φ (η + ζ) := fun x Z => by
  rw [gaugeFun_opT_add D η ζ hη hζ x Z, h₁ x Z, h₂ x Z, add_zero]

theorem gaugeCondT_smul (D : G2Datum) (c : ℝ) (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (hη : TauCeti.IsSmoothForm 𝓘₇ 1 η) (h : GaugeCondT D.φ η) : GaugeCondT D.φ (c • η) :=
  fun x Z => by rw [gaugeFun_opT_smul D c η hη x Z, h x Z, mul_zero]

theorem gaugeCondT_zero (D : G2Datum) : GaugeCondT D.φ (0 : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) :=
  fun x Z => by
    have := gaugeFun_opT_smul D 0 0 (TauCeti.IsSmoothForm.zero 1) x Z
    rw [zero_mul, zero_smul] at this
    exact this

/-- `X = {η ∈ C^{1,α}_δ : η ∈ C¹, 𝔤*_φ(𝖳_φη) = 0}`. -/
def subX (δ : ℝ) : Submodule ℝ (TauCeti.RoughForm 𝓘₇ D.M ℝ 3) where
  carrier := {η | TauCeti.IsSmoothForm 𝓘₇ 1 η ∧ A.weightedNorm 1 δ 0 η ≠ ⊤ ∧ GaugeCondT D.φ η}
  zero_mem' := by
    exact ⟨TauCeti.IsSmoothForm.zero 1, by simp [weightedNorm_zero_form], gaugeCondT_zero D⟩
  add_mem' {u v} hu hv := ⟨hu.1.add hv.1, ne_top_of_le_ne_top
    (ENNReal.add_ne_top.2 ⟨hu.2.1, hv.2.1⟩) (A.weightedNorm_one_add_le δ 0 u v hu.1 hv.1),
    ScaleAtlas.gaugeCondT_add D u v hu.1 hv.1 hu.2.2 hv.2.2⟩
  smul_mem' c u hu := ⟨hu.1.smul c, by
    show A.weightedNorm 1 δ 0 (c • u) ≠ ⊤
    rw [A.weightedNorm_one_smul δ 0 c u hu.1]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu.2.1, ScaleAtlas.gaugeCondT_smul D c u hu.1 hu.2.2⟩

theorem enormOn_subX (hc₀ : 0 < c₀) (δ : ℝ) : ENormOn (A.subX δ) (A.weightedNorm 1 δ 0) where
  fin _ h := h.2.1
  add_le u hu v hv := A.weightedNorm_one_add_le δ 0 u v hu.1 hv.1
  smul c u hu := A.weightedNorm_one_smul δ 0 c u hu.1
  eq_zero u _ h := A.eq_zero_of_weightedNorm_eq_zero hc₀ 1 δ 0 u h

theorem complete_subX (hc₀ : 0 < c₀) (δ : ℝ) (u : ℕ → TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (hu : ∀ n, u n ∈ A.subX δ) (hC : IsNCauchy (A.weightedNorm 1 δ 0) u) :
    ∃ l ∈ A.subX δ, Tendsto (fun n => A.weightedNorm 1 δ 0 (l - u n)) atTop (𝓝 0) := by
  obtain ⟨l, hl1, hl, ht⟩ := A.exists_limit_one hc₀ δ 0 u (fun n => (hu n).1) (fun n => (hu n).2.1) hC
  exact ⟨l, ⟨hl1, hl, A.gaugeCondT_of_tendsto hc₀ δ u l (fun n => (hu n).1) hl1
    (fun n => (hu n).2.2) ht⟩, ht⟩

/-! ### The target `Y` -/

theorem hasWeakExtDeriv_zero {k : ℕ} :
    A.HasWeakExtDeriv (0 : TauCeti.RoughForm 𝓘₇ D.M ℝ k) (0 : TauCeti.RoughForm 𝓘₇ D.M ℝ (k + 1)) := by
  intro x ψ _ _ _
  have e1 : chartReading (A.chart x) (0 : TauCeti.RoughForm 𝓘₇ D.M ℝ k) = 0 :=
    funext fun p => chartReading_zero _ p
  have e2 : chartReading (A.chart x) (0 : TauCeti.RoughForm 𝓘₇ D.M ℝ (k + 1)) = 0 :=
    funext fun p => chartReading_zero _ p
  rw [e1, e2]
  have : dTestWedge ψ (0 : E7 → Alt k) = 0 := by
    funext p
    have := dTestWedge_smul ψ 0 (0 : E7 → Alt k) p
    simpa using this
  simp [this]

/-- `Y`: pairs `(f, h)` of finite `C^{0,α}_{δ;1}` norms with `h` the weak `d` of `f`. -/
def subY (hα : 0 < α) (δ : ℝ) : Submodule ℝ (TauCeti.RoughForm 𝓘₇ D.M ℝ 4 × TauCeti.RoughForm 𝓘₇ D.M ℝ 5) where
  carrier := {y | A.weightedNorm 0 δ 1 y.1 ≠ ⊤ ∧ A.weightedNorm 0 δ 1 y.2 ≠ ⊤ ∧
    A.HasWeakExtDeriv y.1 y.2}
  zero_mem' := ⟨by simp [weightedNorm_zero_form], by simp [weightedNorm_zero_form],
    A.hasWeakExtDeriv_zero⟩
  add_mem' {y z} hy hz := ⟨(A.sub0 4 δ 1).add_mem hy.1 hz.1, (A.sub0 5 δ 1).add_mem hy.2.1 hz.2.1,
    A.hasWeakExtDeriv_add hα δ 1 hy.1 hz.1 hy.2.1 hz.2.1 hy.2.2 hz.2.2⟩
  smul_mem' c y hy := ⟨(A.sub0 4 δ 1).smul_mem c hy.1, (A.sub0 5 δ 1).smul_mem c hy.2.1,
    A.hasWeakExtDeriv_smul c hy.2.2⟩

/-- The norm of `Y`: `‖f‖_{C^{0,α}_{δ;1}} + c ‖h‖_{C^{0,α}_{δ;1}} + |π f|`
(`c = |τ₀|⁻¹`, `π = |τ₀|⁻¹π_K` in the application). -/
noncomputable def NY {G : Type*} [NormedAddCommGroup G] (δ c : ℝ)
    (π : TauCeti.RoughForm 𝓘₇ D.M ℝ 4 → G)
    (y : TauCeti.RoughForm 𝓘₇ D.M ℝ 4 × TauCeti.RoughForm 𝓘₇ D.M ℝ 5) : ℝ≥0∞ :=
  A.weightedNorm 0 δ 1 y.1 + ENNReal.ofReal c * A.weightedNorm 0 δ 1 y.2 + ‖π y.1‖ₑ

theorem enormOn_subY {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hc₀ : 0 < c₀) (hα : 0 < α) (δ c : ℝ) (hc : 0 < c)
    (π : TauCeti.RoughForm 𝓘₇ D.M ℝ 4 → G)
    (hπadd : ∀ f g, A.weightedNorm 0 δ 1 f ≠ ⊤ → A.weightedNorm 0 δ 1 g ≠ ⊤ → π (f + g) = π f + π g)
    (hπsmul : ∀ (a : ℝ) f, π (a • f) = a • π f) :
    ENormOn (A.subY hα δ) (A.NY δ c π) where
  fin y hy := by
    unfold NY
    exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hy.1,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hy.2.1⟩, enorm_ne_top⟩
  add_le y hy z hz := by
    unfold NY
    simp only [Prod.fst_add, Prod.snd_add]
    rw [hπadd _ _ hy.1 hz.1]
    calc A.weightedNorm 0 δ 1 (y.1 + z.1) + ENNReal.ofReal c * A.weightedNorm 0 δ 1 (y.2 + z.2) +
          ‖π y.1 + π z.1‖ₑ
        ≤ (A.weightedNorm 0 δ 1 y.1 + A.weightedNorm 0 δ 1 z.1) +
          ENNReal.ofReal c * (A.weightedNorm 0 δ 1 y.2 + A.weightedNorm 0 δ 1 z.2) +
          (‖π y.1‖ₑ + ‖π z.1‖ₑ) := by
          gcongr
          · exact A.weightedNorm_zero_add_le δ 1 _ _
          · exact A.weightedNorm_zero_add_le δ 1 _ _
          · exact enorm_add_le _ _
      _ = _ := by ring
  smul a y _ := by
    unfold NY
    simp only [Prod.smul_fst, Prod.smul_snd]
    rw [hπsmul, A.weightedNorm_zero_smul, A.weightedNorm_zero_smul, enorm_smul,
      Real.enorm_eq_ofReal_abs]
    ring
  eq_zero y hy h := by
    unfold NY at h
    obtain ⟨h12, h3⟩ := add_eq_zero.1 h
    obtain ⟨h1, h2⟩ := add_eq_zero.1 h12
    have h2' : A.weightedNorm 0 δ 1 y.2 = 0 :=
      (mul_eq_zero.1 h2).resolve_left (ENNReal.ofReal_pos.2 hc).ne'
    exact Prod.ext (A.eq_zero_of_weightedNorm_eq_zero hc₀ 0 δ 1 _ h1)
      (A.eq_zero_of_weightedNorm_eq_zero hc₀ 0 δ 1 _ h2')

theorem complete_subY {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hc₀ : 0 < c₀) (hα : 0 < α) (δ c : ℝ) (hc : 0 < c)
    (π : TauCeti.RoughForm 𝓘₇ D.M ℝ 4 → G) (Cπ : ℝ≥0∞) (hCπ : Cπ ≠ ⊤)
    (hπb : ∀ f, A.weightedNorm 0 δ 1 f ≠ ⊤ → ‖π f‖ₑ ≤ Cπ * A.weightedNorm 0 δ 1 f)
    (y : ℕ → TauCeti.RoughForm 𝓘₇ D.M ℝ 4 × TauCeti.RoughForm 𝓘₇ D.M ℝ 5)
    (hy : ∀ n, y n ∈ A.subY hα δ) (hC : IsNCauchy (A.NY δ c π) y) :
    ∃ l ∈ A.subY hα δ, Tendsto (fun n => A.NY δ c π (l - y n)) atTop (𝓝 0) := by
  have hc' : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  have hC1 : IsNCauchy (A.weightedNorm 0 δ 1) (fun n => (y n).1) := by
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := hC ε hε
    refine ⟨n₀, fun p hp n hn => le_trans ?_ (hn₀ p hp n hn)⟩
    unfold NY
    exact le_trans le_self_add le_self_add
  have hC2 : IsNCauchy (A.weightedNorm 0 δ 1) (fun n => (y n).2) := by
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := hC (ENNReal.ofReal c * ε) (ENNReal.mul_pos hc' hε.ne')
    refine ⟨n₀, fun p hp n hn => ?_⟩
    refine (ENNReal.mul_le_mul_iff_right hc' ENNReal.ofReal_ne_top).1 (le_trans ?_ (hn₀ p hp n hn))
    unfold NY
    exact le_trans le_add_self le_self_add
  obtain ⟨f, hf, tf⟩ := A.exists_limit_zero hc₀ δ 1 (fun n => (y n).1) (fun n => (hy n).1) hC1
  obtain ⟨h, hh, th⟩ := A.exists_limit_zero hc₀ δ 1 (fun n => (y n).2) (fun n => (hy n).2.1) hC2
  refine ⟨(f, h), ⟨hf, hh, A.hasWeakExtDeriv_of_tendsto hc₀ hα δ 1 _ _ f h (fun n => (hy n).1)
    (fun n => (hy n).2.1) (fun n => (hy n).2.2) tf th⟩, ?_⟩
  have hup : Tendsto (fun n => (1 + Cπ) * A.weightedNorm 0 δ 1 (f - (y n).1) +
      ENNReal.ofReal c * A.weightedNorm 0 δ 1 (h - (y n).2)) atTop (𝓝 0) := by
    have := (ENNReal.Tendsto.const_mul (a := 1 + Cπ) tf
      (Or.inr (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hCπ⟩))).add
      (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal c) th (Or.inr ENNReal.ofReal_ne_top))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun n => bot_le)
    (fun n => ?_)
  have hfn : A.weightedNorm 0 δ 1 (f - (y n).1) ≠ ⊤ :=
    (A.sub0 4 δ 1).sub_mem (show f ∈ A.sub0 4 δ 1 from hf) (show (y n).1 ∈ A.sub0 4 δ 1 from (hy n).1)
  show A.weightedNorm 0 δ 1 (f - (y n).1) + ENNReal.ofReal c * A.weightedNorm 0 δ 1 (h - (y n).2) +
    ‖π (f - (y n).1)‖ₑ ≤ _
  calc _ ≤ A.weightedNorm 0 δ 1 (f - (y n).1) + ENNReal.ofReal c * A.weightedNorm 0 δ 1 (h - (y n).2) +
        Cπ * A.weightedNorm 0 δ 1 (f - (y n).1) := by gcongr; exact hπb _ hfn
    _ = _ := by ring

/-! ### The multiplier space `𝔙` -/

theorem ofFunction_add (u v : D.M → ℝ) :
    TauCeti.RoughForm.ofFunction 𝓘₇ (u + v) =
      TauCeti.RoughForm.ofFunction 𝓘₇ u + TauCeti.RoughForm.ofFunction 𝓘₇ v := by
  funext x; ext w; rfl

theorem ofFunction_sub (u v : D.M → ℝ) :
    TauCeti.RoughForm.ofFunction 𝓘₇ (u - v) =
      TauCeti.RoughForm.ofFunction 𝓘₇ u - TauCeti.RoughForm.ofFunction 𝓘₇ v := by
  funext x; ext w; rfl

theorem ofFunction_zero :
    TauCeti.RoughForm.ofFunction 𝓘₇ (0 : D.M → ℝ) = 0 := by
  funext x; ext w; rfl

theorem codiff1_zero (D : G2Datum) (x : D.M) : codiff1 D.φ 0 x = 0 := by
  have := codiff1_smul D 0 0 (TauCeti.IsSmoothForm.zero 1) x
  rwa [zero_smul, zero_mul] at this

/-- `𝔙`: pairs `(V, u)` with `V♭`, `u` of class `C¹` and finite `C^{1,α}_δ` norms, `d*V♭ = 0`,
`I u = 0` (`I = ∫ · dμ` in the application). -/
def subV (δ : ℝ) (I : (D.M → ℝ) → ℝ)
    (hIadd : ∀ u v, ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) 1 u → ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) 1 v → I (u + v) = I u + I v)
    (hIsmul : ∀ (c : ℝ) u, I (c • u) = c * I u) :
    Submodule ℝ (((x : D.M) → TangentSpace 𝓘₇ x) × (D.M → ℝ)) where
  carrier := {v | TauCeti.IsSmoothForm 𝓘₇ 1 (flatφ D.φ v.1) ∧ ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) 1 v.2 ∧
    A.weightedNorm 1 δ 0 (flatφ D.φ v.1) ≠ ⊤ ∧
    A.weightedNorm 1 δ 0 (TauCeti.RoughForm.ofFunction 𝓘₇ v.2) ≠ ⊤ ∧
    (∀ x, codiff1 D.φ (flatφ D.φ v.1) x = 0) ∧ I v.2 = 0}
  zero_mem' := by
    refine ⟨?_, contMDiff_const, ?_, ?_, ?_, ?_⟩
    · rw [Prod.fst_zero, flatφ_zero]; exact TauCeti.IsSmoothForm.zero 1
    · rw [Prod.fst_zero, flatφ_zero, weightedNorm_zero_form]; exact ENNReal.zero_ne_top
    · rw [Prod.snd_zero, ofFunction_zero, weightedNorm_zero_form]; exact ENNReal.zero_ne_top
    · intro x; rw [Prod.fst_zero, flatφ_zero]; exact codiff1_zero D x
    · have := hIsmul 0 0; rwa [zero_smul, zero_mul] at this
  add_mem' {v w} hv hw := by
    simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, flatφ_add, ofFunction_add] at hv hw ⊢
    have hv2 := (TauCeti.isSmoothForm_ofFunction_iff (I := 𝓘₇)).2 hv.2.1
    have hw2 := (TauCeti.isSmoothForm_ofFunction_iff (I := 𝓘₇)).2 hw.2.1
    refine ⟨hv.1.add hw.1, hv.2.1.add hw.2.1, ?_, ?_, fun x => ?_, ?_⟩
    · exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hv.2.2.1, hw.2.2.1⟩)
        (A.weightedNorm_one_add_le δ 0 _ _ hv.1 hw.1)
    · exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hv.2.2.2.1, hw.2.2.2.1⟩)
        (A.weightedNorm_one_add_le δ 0 _ _ hv2 hw2)
    · rw [codiff1_add D _ _ hv.1 hw.1 x, hv.2.2.2.2.1 x, hw.2.2.2.2.1 x, add_zero]
    · rw [hIadd _ _ hv.2.1 hw.2.1, hv.2.2.2.2.2, hw.2.2.2.2.2, add_zero]
  smul_mem' c v hv := by
    simp only [Set.mem_setOf_eq, Prod.smul_fst, Prod.smul_snd, flatφ_smul,
      TauCeti.RoughForm.ofFunction_smul] at hv ⊢
    have hv2 := (TauCeti.isSmoothForm_ofFunction_iff (I := 𝓘₇)).2 hv.2.1
    refine ⟨hv.1.smul c, (show ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) 1 (fun x => c • v.2 x) from
      (contMDiff_const : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) 1 (fun _ : D.M => c)).smul hv.2.1), ?_, ?_,
      fun x => ?_, ?_⟩
    · rw [A.weightedNorm_one_smul δ 0 c _ hv.1]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv.2.2.1
    · rw [A.weightedNorm_one_smul δ 0 c _ hv2]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv.2.2.2.1
    · rw [codiff1_smul D c _ hv.1 x, hv.2.2.2.2.1 x, mul_zero]
    · rw [hIsmul, hv.2.2.2.2.2, mul_zero]

/-- The norm of `𝔙`: `‖V♭‖_{C^{1,α}_δ} + ‖u‖_{C^{1,α}_δ}`. -/
noncomputable def NV (δ : ℝ) (v : ((x : D.M) → TangentSpace 𝓘₇ x) × (D.M → ℝ)) : ℝ≥0∞ :=
  A.weightedNorm 1 δ 0 (flatφ D.φ v.1) + A.weightedNorm 1 δ 0 (TauCeti.RoughForm.ofFunction 𝓘₇ v.2)

theorem enormOn_subV (hc₀ : 0 < c₀) (δ : ℝ) (I : (D.M → ℝ) → ℝ)
    (hIadd : ∀ u v, ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) 1 u → ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) 1 v → I (u + v) = I u + I v)
    (hIsmul : ∀ (c : ℝ) u, I (c • u) = c * I u) :
    ENormOn (A.subV δ I hIadd hIsmul) (A.NV δ) where
  fin v hv := ENNReal.add_ne_top.2 ⟨hv.2.2.1, hv.2.2.2.1⟩
  add_le v hv w hw := by
    have hv2 := (TauCeti.isSmoothForm_ofFunction_iff (I := 𝓘₇)).2 hv.2.1
    have hw2 := (TauCeti.isSmoothForm_ofFunction_iff (I := 𝓘₇)).2 hw.2.1
    unfold NV
    simp only [Prod.fst_add, Prod.snd_add, flatφ_add, ofFunction_add]
    calc _ ≤ (A.weightedNorm 1 δ 0 (flatφ D.φ v.1) + A.weightedNorm 1 δ 0 (flatφ D.φ w.1)) +
          (A.weightedNorm 1 δ 0 (TauCeti.RoughForm.ofFunction 𝓘₇ v.2) +
            A.weightedNorm 1 δ 0 (TauCeti.RoughForm.ofFunction 𝓘₇ w.2)) :=
          add_le_add (A.weightedNorm_one_add_le δ 0 _ _ hv.1 hw.1)
            (A.weightedNorm_one_add_le δ 0 _ _ hv2 hw2)
      _ = _ := add_add_add_comm _ _ _ _
  smul c v hv := by
    have hv2 := (TauCeti.isSmoothForm_ofFunction_iff (I := 𝓘₇)).2 hv.2.1
    unfold NV
    simp only [Prod.smul_fst, Prod.smul_snd, flatφ_smul, TauCeti.RoughForm.ofFunction_smul]
    rw [A.weightedNorm_one_smul δ 0 c _ hv.1, A.weightedNorm_one_smul δ 0 c _ hv2, mul_add]
  eq_zero v hv h := by
    unfold NV at h
    obtain ⟨h1, h2⟩ := add_eq_zero.1 h
    have e1 := A.eq_zero_of_weightedNorm_eq_zero hc₀ 1 δ 0 _ h1
    have e2 := A.eq_zero_of_weightedNorm_eq_zero hc₀ 1 δ 0 _ h2
    refine Prod.ext (flatφ_injective D.φ (by rw [e1, Prod.fst_zero, flatφ_zero])) ?_
    funext x
    have := congrArg (fun a : TauCeti.RoughForm 𝓘₇ D.M ℝ 0 => a x 0) e2
    simpa using this

theorem complete_subV (hc₀ : 0 < c₀) (δ : ℝ) (I : (D.M → ℝ) → ℝ)
    (hIadd : ∀ u v, ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) 1 u → ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) 1 v → I (u + v) = I u + I v)
    (hIsmul : ∀ (c : ℝ) u, I (c • u) = c * I u) (CI : ℝ≥0∞) (hCI : CI ≠ ⊤)
    (hIb : ∀ u, ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) 1 u →
      ENNReal.ofReal |I u| ≤ CI * A.weightedNorm 1 δ 0 (TauCeti.RoughForm.ofFunction 𝓘₇ u))
    (v : ℕ → ((x : D.M) → TangentSpace 𝓘₇ x) × (D.M → ℝ))
    (hv : ∀ n, v n ∈ A.subV δ I hIadd hIsmul) (hC : IsNCauchy (A.NV δ) v) :
    ∃ l ∈ A.subV δ I hIadd hIsmul, Tendsto (fun n => A.NV δ (l - v n)) atTop (𝓝 0) := by
  have hC1 : IsNCauchy (A.weightedNorm 1 δ 0) (fun n => flatφ D.φ (v n).1) := by
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := hC ε hε
    refine ⟨n₀, fun p hp n hn => le_trans ?_ (hn₀ p hp n hn)⟩
    unfold NV; rw [Prod.fst_sub, flatφ_sub]; exact le_self_add
  have hC2 : IsNCauchy (A.weightedNorm 1 δ 0)
      (fun n => TauCeti.RoughForm.ofFunction 𝓘₇ (v n).2) := by
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := hC ε hε
    refine ⟨n₀, fun p hp n hn => le_trans ?_ (hn₀ p hp n hn)⟩
    unfold NV; rw [Prod.snd_sub, ofFunction_sub]; exact le_add_self
  have hv2 : ∀ n, TauCeti.IsSmoothForm 𝓘₇ 1 (TauCeti.RoughForm.ofFunction 𝓘₇ (v n).2) :=
    fun n => (TauCeti.isSmoothForm_ofFunction_iff (I := 𝓘₇)).2 (hv n).2.1
  obtain ⟨a, ha1, ha, ta⟩ := A.exists_limit_one hc₀ δ 0 _ (fun n => (hv n).1)
    (fun n => (hv n).2.2.1) hC1
  obtain ⟨b, hb1, hb, tb⟩ := A.exists_limit_one hc₀ δ 0 _ hv2 (fun n => (hv n).2.2.2.1) hC2
  obtain ⟨V, hV⟩ := exists_flatφ_eq D.φ a
  set u : D.M → ℝ := fun x => b x 0 with hu
  have hbu : TauCeti.RoughForm.ofFunction 𝓘₇ u = b := (TauCeti.RoughForm.eq_ofFunction b).symm
  have hu1 : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) 1 u := by
    rw [← TauCeti.isSmoothForm_ofFunction_iff (I := 𝓘₇), hbu]; exact hb1
  have hIu : I u = 0 := by
    have hbd : ∀ n, ENNReal.ofReal |I u| ≤ CI * A.weightedNorm 1 δ 0 (b - TauCeti.RoughForm.ofFunction 𝓘₇ (v n).2) := by
      intro n
      have e : u - (v n).2 = u + (-1 : ℝ) • (v n).2 := by rw [neg_one_smul, sub_eq_add_neg]
      have hI : I (u - (v n).2) = I u := by
        rw [e, hIadd u ((-1 : ℝ) • (v n).2) hu1 (show ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) 1 (fun x => (-1 : ℝ) • (v n).2 x)
          from (contMDiff_const : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) 1 (fun _ : D.M => (-1 : ℝ))).smul (hv n).2.1), hIsmul, (hv n).2.2.2.2.2, mul_zero, add_zero]
      have := hIb (u - (v n).2) (hu1.sub (hv n).2.1)
      rwa [hI, ofFunction_sub, hbu] at this
    have ht : Tendsto (fun n => CI * A.weightedNorm 1 δ 0 (b - TauCeti.RoughForm.ofFunction 𝓘₇ (v n).2))
        atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul tb (Or.inr hCI)
    have h0 : ENNReal.ofReal |I u| ≤ 0 := ge_of_tendsto ht (Eventually.of_forall hbd)
    rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h0
    exact abs_nonpos_iff.1 h0
  refine ⟨(V, u), ⟨by simpa [hV] using ha1, hu1, by simpa [hV] using ha, by rw [hbu]; exact hb,
    by
      rw [hV]
      exact A.codiff1_of_tendsto hc₀ δ _ a (fun n => (hv n).1) ha1 (fun n => (hv n).2.2.2.2.1) ta,
    hIu⟩, ?_⟩
  have e : (fun n => A.NV δ ((V, u) - v n)) = fun n =>
      A.weightedNorm 1 δ 0 (a - flatφ D.φ (v n).1) +
        A.weightedNorm 1 δ 0 (b - TauCeti.RoughForm.ofFunction 𝓘₇ (v n).2) := by
    funext n
    unfold NV
    rw [Prod.fst_sub, Prod.snd_sub, flatφ_sub, ofFunction_sub, hV, hbu]
  rw [e]
  simpa using ta.add tb

end ScaleAtlas

end Existence
end EinsteinSmallDiameter
