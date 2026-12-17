import EinsteinSmallDiameter.Existence.DiracSchauder

/-!
# Local Hölder classes `C^{m,α}` defined through first partial derivatives (regularity node)

`HC α m U f` ("`f` is of class `C^{m,α}` on `U`, locally") is defined by recursion on `m` using only
FIRST partial derivatives `pd f j = Df(·) eⱼ`:
* `HC α 0 U f`: `f` is continuous on `U` and every point of `U` has a ball inside `U` on which `f`
  is `α`-Hölder;
* `HC α (m+1) U f`: `f` is differentiable on `U` and every `pd f j` is `HC α m U`.

This avoids iterated derivatives and Faà di Bruno: products and compositions with smooth maps are
handled by induction on `m` (`HC.bilin`, `HC.comp`), and `HC` for all `m` gives `C^∞`
(`HC.contDiffOn_infty`). Domain: `ℝ⁷ = EuclideanSpace ℝ (Fin 7)`, `U` open.
-/

open Metric Set
open scoped NNReal ContDiff Topology

namespace EinsteinSmallDiameter
namespace Existence

local notation "R7" => EuclideanSpace ℝ (Fin 7)

/-- `HC α m U f`: `f` is locally of class `C^{m,α}` on `U` (recursive definition through first
partial derivatives, see the module docstring). -/
def HC {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (α : ℝ≥0) :
    ℕ → Set R7 → (R7 → F) → Prop
  | 0, U, f => ContinuousOn f U ∧
      ∀ y ∈ U, ∃ r > 0, ball y r ⊆ U ∧ ∃ C : ℝ≥0, HolderOnWith C α f (ball y r)
  | m + 1, U, f => DifferentiableOn ℝ f U ∧ ∀ j : Fin 7, HC α m U (pd f j)

section

variable {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] {α : ℝ≥0}

theorem HC_zero_iff {U : Set R7} {f : R7 → F} :
    HC α 0 U f ↔ ContinuousOn f U ∧
      ∀ y ∈ U, ∃ r > 0, ball y r ⊆ U ∧ ∃ C : ℝ≥0, HolderOnWith C α f (ball y r) := Iff.rfl

theorem HC_succ_iff {m : ℕ} {U : Set R7} {f : R7 → F} :
    HC α (m + 1) U f ↔ DifferentiableOn ℝ f U ∧ ∀ j : Fin 7, HC α m U (pd f j) := Iff.rfl

/-- A linear map on `ℝ⁷` is the sum of its values on the basis vectors. -/
theorem clm_eq_sum_single (L : R7 →L[ℝ] F) :
    L = ∑ j : Fin 7, (EuclideanSpace.proj j : R7 →L[ℝ] ℝ).smulRight (L (EuclideanSpace.single j 1)) := by
  ext v
  rw [ContinuousLinearMap.sum_apply]
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 7) ℝ).sum_repr v]
  simp [map_sum, map_smul]

/-- `‖L‖ ≤ ∑ⱼ ‖L eⱼ‖` for a linear map on `ℝ⁷`. -/
theorem norm_clm_le_sum_single (L : R7 →L[ℝ] F) :
    ‖L‖ ≤ ∑ j : Fin 7, ‖L (EuclideanSpace.single j 1)‖ := by
  conv_lhs => rw [clm_eq_sum_single L]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [ContinuousLinearMap.norm_smulRight_apply]
  have : ‖(EuclideanSpace.proj j : R7 →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      simpa using PiLp.norm_apply_le v j
  nlinarith [norm_nonneg (L (EuclideanSpace.single j 1))]

/-- `fderiv f` is the sum of the partial derivatives (pointwise identity). -/
theorem fderiv_eq_sum_pd (f : R7 → F) (x : R7) :
    fderiv ℝ f x = ∑ j : Fin 7, (EuclideanSpace.proj j : R7 →L[ℝ] ℝ).smulRight (pd f j x) :=
  clm_eq_sum_single _

/-- Hölder partial derivatives give a Hölder derivative (constant `7C`). -/
theorem holderOnWith_fderiv_of_pd {f : R7 → F} {s : Set R7} {C : ℝ≥0}
    (h : ∀ j, HolderOnWith C α (pd f j) s) : HolderOnWith (7 * C) α (fderiv ℝ f) s := by
  refine SchauderAux.holderOnWith_of_dist_le fun x hx y hy => ?_
  rw [dist_eq_norm]
  have hsub : fderiv ℝ f x - fderiv ℝ f y =
      ∑ j : Fin 7, (EuclideanSpace.proj j : R7 →L[ℝ] ℝ).smulRight (pd f j x - pd f j y) := by
    rw [fderiv_eq_sum_pd f x, fderiv_eq_sum_pd f y, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ext v; simp [smul_sub]
  refine (norm_clm_le_sum_single _).trans ?_
  have hj : ∀ j : Fin 7, ‖(fderiv ℝ f x - fderiv ℝ f y) (EuclideanSpace.single j 1)‖ ≤
      C * dist x y ^ (α : ℝ) := fun j => by
    have := (h j).dist_le hx hy
    rw [dist_eq_norm] at this
    simpa [pd] using this
  calc ∑ j : Fin 7, ‖(fderiv ℝ f x - fderiv ℝ f y) (EuclideanSpace.single j 1)‖
      ≤ ∑ _j : Fin 7, (C : ℝ) * dist x y ^ (α : ℝ) := Finset.sum_le_sum fun j _ => hj j
    _ = ((7 * C : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by simp; ring

/-- A Hölder derivative gives Hölder partial derivatives (same constant). -/
theorem holderOnWith_pd_of_fderiv {f : R7 → F} {s : Set R7} {C : ℝ≥0}
    (h : HolderOnWith C α (fderiv ℝ f) s) (j : Fin 7) : HolderOnWith C α (pd f j) s := by
  refine SchauderAux.holderOnWith_of_dist_le fun x hx y hy => ?_
  rw [dist_eq_norm]
  exact (norm_pd_sub_le f j x y).trans (by rw [← dist_eq_norm]; exact h.dist_le hx hy)

/-- Local Lipschitz bound from continuous partial derivatives: near every point of an open set
where `f` is differentiable with continuous partials, `f` is `α`-Hölder on a small ball. -/
theorem exists_holder_of_pd {f : R7 → F} {U : Set R7} (hU : IsOpen U) (hα1 : α ≤ 1)
    (hf : DifferentiableOn ℝ f U) (hpd : ∀ j, ContinuousOn (pd f j) U) {y : R7} (hy : y ∈ U) :
    ∃ r > 0, ball y r ⊆ U ∧ ∃ C : ℝ≥0, HolderOnWith C α f (ball y r) := by
  obtain ⟨r₀, hr₀, hr₀U⟩ := Metric.isOpen_iff.1 hU y hy
  have hev : ∀ j : Fin 7, ∀ᶠ x in 𝓝 y, ‖pd f j x‖ < ‖pd f j y‖ + 1 := fun j =>
    ((hpd j).continuousAt (hU.mem_nhds hy)).norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff_ball.1 (Filter.eventually_all.2 hev)
  set r := min (min r₀ δ) (1 / 2) with hr
  have hr0 : 0 < r := lt_min (lt_min hr₀ hδ) (by norm_num)
  have hrU : ball y r ⊆ U := (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans hr₀U
  set M : ℝ := ∑ j : Fin 7, (‖pd f j y‖ + 1) with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun j _ => by positivity
  have hbd : ∀ x ∈ ball y r, ‖fderiv ℝ f x‖₊ ≤ M.toNNReal := fun x hx => by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hM0]
    have hxδ : x ∈ ball y δ := ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hx
    refine (norm_clm_le_sum_single _).trans (Finset.sum_le_sum fun j _ => ?_)
    exact (hδb x hxδ j).le
  have hlip : LipschitzOnWith M.toNNReal f (ball y r) :=
    (convex_ball y r).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x hx => (hf x (hrU hx)).differentiableAt (hU.mem_nhds (hrU hx))) hbd
  refine ⟨r, hr0, hrU, M.toNNReal * 1 ^ ((1 : ℝ≥0) - α : ℝ), ?_⟩
  refine hlip.holderOnWith.of_le (D := 1) (fun x hx z hz => ?_) hα1
  rw [edist_dist]
  have : dist x z < 1 := by
    have := dist_triangle_right x z y
    have h1 := mem_ball.1 hx; have h2 := mem_ball.1 hz
    have : r ≤ 1 / 2 := min_le_right _ _
    linarith
  simpa using ENNReal.ofReal_le_ofReal this.le

namespace HC

variable {m : ℕ} {U V : Set R7} {f g : R7 → F}

theorem continuousOn (h : HC α m U f) : ContinuousOn f U := by
  cases m with
  | zero => exact h.1
  | succ m => exact h.1.continuousOn

theorem differentiableOn (h : HC α (m + 1) U f) : DifferentiableOn ℝ f U := h.1

theorem pd' (h : HC α (m + 1) U f) (j : Fin 7) : HC α m U (pd f j) := h.2 j

/-- Restriction to an open subset. -/
theorem mono (h : HC α m U f) (hV : IsOpen V) (hVU : V ⊆ U) : HC α m V f := by
  induction m generalizing f with
  | zero =>
    refine ⟨h.1.mono hVU, fun y hy => ?_⟩
    obtain ⟨r, hr, -, C, hC⟩ := h.2 y (hVU hy)
    obtain ⟨r', hr', hr'V⟩ := Metric.isOpen_iff.1 hV y hy
    exact ⟨min r r', lt_min hr hr', (ball_subset_ball (min_le_right _ _)).trans hr'V, C,
      hC.mono (ball_subset_ball (min_le_left _ _))⟩
  | succ m ih => exact ⟨h.1.mono hVU, fun j => ih (h.2 j)⟩

/-- Partial derivatives of functions that agree on an open set agree there. -/
theorem _root_.EinsteinSmallDiameter.Existence.pd_congr {U : Set R7} (hU : IsOpen U)
    {f g : R7 → F} (hfg : EqOn f g U) (j : Fin 7) : EqOn (pd f j) (pd g j) U := fun x hx => by
  unfold pd
  rw [Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hfg)]

/-- `HC` only depends on the values on the (open) set. -/
theorem congr (h : HC α m U f) (hU : IsOpen U) (hfg : EqOn f g U) : HC α m U g := by
  induction m generalizing f g with
  | zero =>
    refine ⟨h.1.congr hfg.symm, fun y hy => ?_⟩
    obtain ⟨r, hr, hrU, C, hC⟩ := h.2 y hy
    refine ⟨r, hr, hrU, C, fun x hx z hz => ?_⟩
    rw [← hfg (hrU hx), ← hfg (hrU hz)]
    exact hC x hx z hz
  | succ m ih =>
    exact ⟨h.1.congr hfg.symm, fun j => ih (h.2 j) (pd_congr hU hfg j)⟩

/-- `HC` is a local property. -/
theorem of_local (hU : IsOpen U)
    (h : ∀ y ∈ U, ∃ V ⊆ U, IsOpen V ∧ y ∈ V ∧ HC α m V f) : HC α m U f := by
  induction m generalizing f with
  | zero =>
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · obtain ⟨V, -, hV, hyV, hf⟩ := h y hy
      exact ((hf.1 y hyV).continuousAt (hV.mem_nhds hyV)).continuousWithinAt
    · obtain ⟨V, hVU, -, hyV, hf⟩ := h y hy
      obtain ⟨r, hr, hrV, C, hC⟩ := hf.2 y hyV
      exact ⟨r, hr, hrV.trans hVU, C, hC⟩
  | succ m ih =>
    refine ⟨fun y hy => ?_, fun j => ih fun y hy => ?_⟩
    · obtain ⟨V, -, hV, hyV, hf⟩ := h y hy
      exact ((hf.1 y hyV).differentiableAt (hV.mem_nhds hyV)).differentiableWithinAt
    · obtain ⟨V, hVU, hV, hyV, hf⟩ := h y hy
      exact ⟨V, hVU, hV, hyV, hf.2 j⟩

/-- `C^{m+1,α} ⊆ C^{m,α}` (for `α ≤ 1`). -/
theorem of_succ (hU : IsOpen U) (hα1 : α ≤ 1) (h : HC α (m + 1) U f) : HC α m U f := by
  induction m generalizing f with
  | zero =>
    exact ⟨h.1.continuousOn, fun y hy => exists_holder_of_pd hU hα1 h.1 (fun j => (h.2 j).1) hy⟩
  | succ m ih => exact ⟨h.1, fun j => ih (h.2 j)⟩

theorem of_le (hU : IsOpen U) (hα1 : α ≤ 1) {k : ℕ} (hkm : k ≤ m) (h : HC α m U f) :
    HC α k U f := by
  induction m with
  | zero => rwa [Nat.le_zero.1 hkm]
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hkm) with h' | h'
    · exact ih (Nat.lt_succ_iff.1 h') (h.of_succ hU hα1)
    · rw [h']; exact h

/-- `C^{m,α}` implies `C^m`. -/
theorem contDiffOn (hU : IsOpen U) (h : HC α m U f) : ContDiffOn ℝ m f U := by
  induction m generalizing f with
  | zero => exact contDiffOn_zero.2 h.1
  | succ m ih =>
    have hcast : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 := by push_cast; rfl
    rw [hcast, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨h.1, by simp, ?_⟩
    have hfun : fderiv ℝ f = fun x => ∑ j : Fin 7,
        (EuclideanSpace.proj j : R7 →L[ℝ] ℝ).smulRight (pd f j x) := by
      funext x; rw [fderiv_eq_sum_pd f x]
    rw [hfun]
    exact ContDiffOn.sum fun j _ => contDiffOn_const.smulRight (ih (h.2 j))

/-- `C^{m,α}` for every `m` implies `C^∞`. -/
theorem contDiffOn_infty (hU : IsOpen U) (h : ∀ m, HC α m U f) : ContDiffOn ℝ ∞ f U :=
  _root_.contDiffOn_infty.2 fun m => (h m).contDiffOn hU

/-- Smooth functions are `C^{m,α}` for every `m` (`α ≤ 1`). -/
theorem of_contDiffOn (hU : IsOpen U) (hα1 : α ≤ 1) (h : ContDiffOn ℝ ∞ f U) : HC α m U f := by
  induction m generalizing f with
  | zero =>
    refine ⟨h.continuousOn, fun y hy => exists_holder_of_pd hU hα1
      (h.differentiableOn (by simp)) (fun j => ?_) hy⟩
    exact ((h.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const)
  | succ m ih =>
    refine ⟨h.differentiableOn (by simp), fun j => ih ?_⟩
    exact (h.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

theorem const (hU : IsOpen U) (hα1 : α ≤ 1) (c : F) : HC α m U (fun _ => c) :=
  of_contDiffOn hU hα1 contDiffOn_const

theorem add (hU : IsOpen U) (hf : HC α m U f) (hg : HC α m U g) : HC α m U (f + g) := by
  induction m generalizing f g with
  | zero =>
    refine ⟨hf.1.add hg.1, fun y hy => ?_⟩
    obtain ⟨r, hr, hrU, C, hC⟩ := hf.2 y hy
    obtain ⟨r', hr', -, C', hC'⟩ := hg.2 y hy
    refine ⟨min r r', lt_min hr hr', (ball_subset_ball (min_le_left _ _)).trans hrU, C + C', ?_⟩
    exact (hC.mono (ball_subset_ball (min_le_left _ _))).add
      (hC'.mono (ball_subset_ball (min_le_right _ _)))
  | succ m ih =>
    refine ⟨hf.1.add hg.1, fun j => (ih (hf.2 j) (hg.2 j)).congr hU fun x hx => ?_⟩
    have h1 := (hf.1 x hx).differentiableAt (hU.mem_nhds hx)
    have h2 := (hg.1 x hx).differentiableAt (hU.mem_nhds hx)
    simp [pd, fderiv_add h1 h2]

theorem neg (hU : IsOpen U) (hf : HC α m U f) : HC α m U (-f) := by
  induction m generalizing f with
  | zero =>
    refine ⟨hf.1.neg, fun y hy => ?_⟩
    obtain ⟨r, hr, hrU, C, hC⟩ := hf.2 y hy
    refine ⟨r, hr, hrU, C, SchauderAux.holderOnWith_of_dist_le fun x hx z hz => ?_⟩
    simpa [dist_neg_neg] using hC.dist_le hx hz
  | succ m ih =>
    refine ⟨hf.1.neg, fun j => (ih (hf.2 j)).congr hU fun x hx => ?_⟩
    simp [pd, fderiv_neg]

theorem sub (hU : IsOpen U) (hf : HC α m U f) (hg : HC α m U g) : HC α m U (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hU (hg.neg hU)

theorem sum (hU : IsOpen U) (hα1 : α ≤ 1) {ι : Type*} (s : Finset ι) {f : ι → R7 → F}
    (h : ∀ i ∈ s, HC α m U (f i)) : HC α m U (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const hU hα1 (0 : F)
  | insert a s ha ih =>
    have := (h a (Finset.mem_insert_self a s)).add hU
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine this.congr hU fun x _ => ?_
    simp [Finset.sum_insert ha]

/-- On a ball of radius `≤ 1`, a Hölder function is bounded by its value at the centre plus the
constant. -/
theorem _root_.EinsteinSmallDiameter.Existence.norm_le_of_holder {f : R7 → F} {y : R7} {r : ℝ}
    (hr1 : r ≤ 1) {C : ℝ≥0} (hC : HolderOnWith C α f (ball y r)) {x : R7} (hx : x ∈ ball y r) :
    ‖f x‖ ≤ ‖f y‖ + C := by
  have hy : y ∈ ball y r := mem_ball_self (pos_of_mem_ball hx)
  have h1 := hC.dist_le hx hy
  have hd : dist x y ^ (α : ℝ) ≤ 1 :=
    Real.rpow_le_one dist_nonneg ((mem_ball.1 hx).le.trans hr1) α.coe_nonneg
  have : ‖f x‖ ≤ ‖f y‖ + dist (f x) (f y) := by
    rw [dist_eq_norm]; linarith [norm_le_insert' (f x) (f y)]
  nlinarith [C.coe_nonneg]

/-- Bilinear expressions of `C^{m,α}` functions are `C^{m,α}`. -/
theorem bilin (hU : IsOpen U) (hα1 : α ≤ 1) (b : F →L[ℝ] G →L[ℝ] H) {f : R7 → F} {g : R7 → G}
    (hf : HC α m U f) (hg : HC α m U g) : HC α m U (fun x => b (f x) (g x)) := by
  induction m generalizing f g with
  | zero =>
    refine ⟨(b.continuous.comp_continuousOn hf.1).clm_apply hg.1, fun y hy => ?_⟩
    obtain ⟨r, hr, hrU, C, hC⟩ := hf.2 y hy
    obtain ⟨r', hr', -, C', hC'⟩ := hg.2 y hy
    set ρ := min (min r r') 1 with hρ
    have hρ0 : 0 < ρ := lt_min (lt_min hr hr') one_pos
    have hsub : ball y ρ ⊆ ball y r := ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
    have hsub' : ball y ρ ⊆ ball y r' :=
      ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
    have hC1 := hC.mono hsub
    have hC1' := hC'.mono hsub'
    have hρ1 : ρ ≤ 1 := min_le_right _ _
    refine ⟨ρ, hρ0, hsub.trans hrU,
      (‖b‖ * (C * (‖g y‖ + C') + (‖f y‖ + C) * C')).toNNReal,
      SchauderAux.holderOnWith_of_dist_le fun x hx z hz => ?_⟩
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm]
    have e : b (f x) (g x) - b (f z) (g z) = b (f x - f z) (g x) + b (f z) (g x - g z) := by
      simp [map_sub, sub_apply]
    rw [e]
    have hfx := hC1.dist_le hx hz
    have hgx := hC1'.dist_le hx hz
    rw [dist_eq_norm] at hfx hgx
    have hgb := norm_le_of_holder hρ1 hC1' hx
    have hfb := norm_le_of_holder hρ1 hC1 hz
    have t1 : ‖b (f x - f z) (g x)‖ ≤ ‖b‖ * ‖f x - f z‖ * ‖g x‖ := b.le_opNorm₂ _ _
    have t2 : ‖b (f z) (g x - g z)‖ ≤ ‖b‖ * ‖f z‖ * ‖g x - g z‖ := b.le_opNorm₂ _ _
    have hd : 0 ≤ dist x z ^ (α : ℝ) := by positivity
    have hb := norm_nonneg b
    calc ‖b (f x - f z) (g x) + b (f z) (g x - g z)‖
        ≤ ‖b‖ * ‖f x - f z‖ * ‖g x‖ + ‖b‖ * ‖f z‖ * ‖g x - g z‖ :=
          (norm_add_le _ _).trans (add_le_add t1 t2)
      _ ≤ ‖b‖ * (C * dist x z ^ (α : ℝ)) * (‖g y‖ + C') +
          ‖b‖ * (‖f y‖ + C) * (C' * dist x z ^ (α : ℝ)) := by
          gcongr
      _ = ‖b‖ * (C * (‖g y‖ + C') + (‖f y‖ + C) * C') * dist x z ^ (α : ℝ) := by ring
  | succ m ih =>
    have hd : ∀ x ∈ U, HasFDerivAt (fun y => b (f y) (g y))
        (b.precompR R7 (f x) (fderiv ℝ g x) + b.precompL R7 (fderiv ℝ f x) (g x)) x :=
      fun x hx => b.hasFDerivAt_of_bilinear
        ((hf.1 x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
        ((hg.1 x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
    refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt, fun j => ?_⟩
    have h1 := ih (hf.of_succ hU hα1) (hg.2 j)
    have h2 := ih (hf.2 j) (hg.of_succ hU hα1)
    refine (h1.add hU h2).congr hU fun x hx => ?_
    simp only [pd, (hd x hx).fderiv, Pi.add_apply]
    simp [ContinuousLinearMap.precompR, ContinuousLinearMap.precompL]


/-- Composition with a smooth function of `(p, u(p))`: if `u` is `C^{m,α}` and `Φ` is smooth on an
open set containing the graph of `u` over `U`, then `p ↦ Φ(p, u(p))` is `C^{m,α}`. (Replaces a
Faà di Bruno formula: the induction on `m` generalises over `Φ`.) -/
theorem comp {F' G' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup G']
    [NormedSpace ℝ G'] (hU : IsOpen U) (hα1 : α ≤ 1) {O : Set (R7 × F')} (hO : IsOpen O)
    {Φ : R7 × F' → G'} (hΦ : ContDiffOn ℝ ∞ Φ O) {u : R7 → F'} (hu : HC α m U u)
    (huO : ∀ p ∈ U, (p, u p) ∈ O) : HC α m U (fun p => Φ (p, u p)) := by
  induction m generalizing G' Φ with
  | zero =>
    refine ⟨hΦ.continuousOn.comp (continuousOn_id.prodMk hu.1) huO, fun y hy => ?_⟩
    obtain ⟨K, t, ht, hK⟩ :=
      ((hΦ.contDiffAt (hO.mem_nhds (huO y hy))).of_le (by simp)).exists_lipschitzOnWith
    have hcont : ContinuousAt (fun p => (p, u p)) y :=
      continuousAt_id.prodMk ((hu.1 y hy).continuousAt (hU.mem_nhds hy))
    obtain ⟨δ, hδ, hδt⟩ := Metric.eventually_nhds_iff_ball.1 (hcont.eventually_mem ht)
    obtain ⟨r, hr, hrU, C, hC⟩ := hu.2 y hy
    set ρ := min (min δ r) (1 / 2) with hρ
    have hρ0 : 0 < ρ := lt_min (lt_min hδ hr) (by norm_num)
    have hsr : ball y ρ ⊆ ball y r := ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
    have hsδ : ball y ρ ⊆ ball y δ := ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
    refine ⟨ρ, hρ0, hsr.trans hrU, K * (1 + C), SchauderAux.holderOnWith_of_dist_le
      fun x hx z hz => ?_⟩
    have h1 := hK.dist_le_mul _ (hδt x (hsδ hx)) _ (hδt z (hsδ hz))
    have hxz : dist x z ≤ 1 := by
      have := dist_triangle_right x z y
      have h1 := mem_ball.1 hx; have h2 := mem_ball.1 hz
      have : ρ ≤ 1 / 2 := min_le_right _ _
      linarith
    have hpow : dist x z ≤ dist x z ^ (α : ℝ) :=
      Real.self_le_rpow_of_le_one dist_nonneg hxz (by exact_mod_cast hα1)
    have hu' := hC.dist_le (hsr hx) (hsr hz)
    have hpd : dist (x, u x) (z, u z) ≤ (1 + C) * dist x z ^ (α : ℝ) := by
      rw [Prod.dist_eq]
      refine max_le ?_ ?_
      · nlinarith [C.coe_nonneg, Real.rpow_nonneg (dist_nonneg (x := x) (y := z)) (α : ℝ)]
      · nlinarith [C.coe_nonneg, Real.rpow_nonneg (dist_nonneg (x := x) (y := z)) (α : ℝ)]
    calc dist (Φ (x, u x)) (Φ (z, u z)) ≤ K * dist (x, u x) (z, u z) := h1
      _ ≤ K * ((1 + C) * dist x z ^ (α : ℝ)) := by gcongr
      _ = ((K * (1 + C) : ℝ≥0) : ℝ) * dist x z ^ (α : ℝ) := by push_cast; ring
  | succ m ih =>
    have hdiff : ∀ p ∈ U, HasFDerivAt (fun p => Φ (p, u p))
        ((fderiv ℝ Φ (p, u p)).comp ((ContinuousLinearMap.id ℝ R7).prod (fderiv ℝ u p))) p :=
      fun p hp => by
        have hΦd : DifferentiableAt ℝ Φ (p, u p) :=
          (hΦ.differentiableOn (by simp) _ (huO p hp)).differentiableAt (hO.mem_nhds (huO p hp))
        have hud : HasFDerivAt u (fderiv ℝ u p) p :=
          ((hu.1 p hp).differentiableAt (hU.mem_nhds hp)).hasFDerivAt
        exact hΦd.hasFDerivAt.comp p ((hasFDerivAt_id p).prodMk hud)
    refine ⟨fun p hp => (hdiff p hp).differentiableAt.differentiableWithinAt, fun j => ?_⟩
    have hD : ContDiffOn ℝ ∞ (fderiv ℝ Φ) O := hΦ.fderiv_of_isOpen hO (by simp)
    have h1 := ih (Φ := fun q => fderiv ℝ Φ q ((EuclideanSpace.single j 1 : R7), (0 : F')))
      (hD.clm_apply contDiffOn_const) (hu.of_succ hU hα1)
    have h2 := ih (Φ := fun q => (fderiv ℝ Φ q).comp (ContinuousLinearMap.inr ℝ R7 F'))
      (hD.clm_comp contDiffOn_const) (hu.of_succ hU hα1)
    have h3 := bilin hU hα1 (ContinuousLinearMap.apply ℝ G') (hu.2 j) h2
    refine (h1.add hU h3).congr hU fun p hp => ?_
    simp only [pd, (hdiff p hp).fderiv, Pi.add_apply, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.inr_apply]
    rw [← map_add]
    simp


end HC

end

end Existence
end EinsteinSmallDiameter
