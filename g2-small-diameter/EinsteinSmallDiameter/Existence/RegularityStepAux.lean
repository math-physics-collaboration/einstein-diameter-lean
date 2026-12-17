import EinsteinSmallDiameter.Existence.RegularityHolder
import EinsteinSmallDiameter.Existence.GenericArzela

open Metric Set Filter
open scoped NNReal ContDiff Topology

namespace EinsteinSmallDiameter
namespace Existence

local notation "R7" => EuclideanSpace ℝ (Fin 7)

theorem exists_subseq_R7 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {U : Set R7} (hU : IsOpen U) {α : ℝ≥0} (hα : 0 < α)
    (u : ℕ → R7 → F) (hu : ∀ n, ContDiffOn ℝ 1 (u n) U)
    (hbd : ∀ K ⊆ U, IsCompact K → ∃ C : ℝ≥0, ∀ n,
      (∀ x ∈ K, ‖u n x‖ ≤ C ∧ ‖fderiv ℝ (u n) x‖ ≤ C) ∧
        HolderOnWith C α (fderiv ℝ (u n)) K) :
    ∃ (φ : ℕ → ℕ) (v : R7 → F), StrictMono φ ∧ ContDiffOn ℝ 1 v U ∧
      TendstoLocallyUniformlyOn (fun n => u (φ n)) v atTop U ∧
      TendstoLocallyUniformlyOn (fun n => fderiv ℝ (u (φ n))) (fderiv ℝ v) atTop U :=
  exists_subseq_tendsto_C1 (U := (U : Set E7)) hU hα u hu hbd


section
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {α : ℝ≥0}

/-- `φ` is `C¹` on the ball `B(c, ρ)` with `‖Dφ‖ ≤ S` and `Dφ` `α`-Hölder with constant `H`. -/
def Nice (α : ℝ≥0) (φ : R7 → G) (c : R7) (ρ : ℝ) (S H : ℝ≥0) : Prop :=
  DifferentiableOn ℝ φ (ball c ρ) ∧ (∀ x ∈ ball c ρ, ‖fderiv ℝ φ x‖ ≤ S) ∧
    HolderOnWith H α (fderiv ℝ φ) (ball c ρ)

variable {φ : R7 → G} {c : R7} {ρ ρ' : ℝ} {S S' H H' : ℝ≥0}

theorem Nice.mono (h : Nice α φ c ρ S H) (hρ : ρ' ≤ ρ) (hS : S ≤ S') (hH : H ≤ H') :
    Nice α φ c ρ' S' H' :=
  ⟨h.1.mono (ball_subset_ball hρ), fun x hx => (h.2.1 x (ball_subset_ball hρ hx)).trans
    (by exact_mod_cast hS), (h.2.2.mono (ball_subset_ball hρ)).mono_const hH⟩

theorem Nice.lip (h : Nice α φ c ρ S H) : LipschitzOnWith S φ (ball c ρ) :=
  (convex_ball c ρ).lipschitzOnWith_of_nnNorm_fderiv_le
    (fun x hx => (h.1 x hx).differentiableAt (isOpen_ball.mem_nhds hx))
    (fun x hx => by rw [← NNReal.coe_le_coe, coe_nnNorm]; exact h.2.1 x hx)

theorem Nice.norm_le (h : Nice α φ c ρ S H) (hρ : ρ ≤ 1) {x : R7} (hx : x ∈ ball c ρ) :
    ‖φ x‖ ≤ ‖φ c‖ + S := by
  have hc : c ∈ ball c ρ := mem_ball_self (pos_of_mem_ball hx)
  have h1 := h.lip.dist_le_mul x hx c hc
  rw [dist_eq_norm, dist_eq_norm] at h1
  have h2 : ‖x - c‖ ≤ 1 := (mem_ball_iff_norm.1 hx).le.trans hρ
  have : ‖φ x‖ ≤ ‖φ c‖ + ‖φ x - φ c‖ := by
    have := norm_le_insert' (φ x) (φ c); linarith
  nlinarith [S.coe_nonneg, norm_nonneg (x - c)]

theorem Nice.holder (h : Nice α φ c ρ S H) (hρ : ρ ≤ 1 / 2) (hα1 : α ≤ 1) :
    HolderOnWith S α φ (ball c ρ) := by
  refine SchauderAux.holderOnWith_of_dist_le fun x hx z hz => ?_
  have h1 := h.lip.dist_le_mul x hx z hz
  have hd : dist x z ≤ 1 := by
    have := dist_triangle_right x z c
    have h1 := mem_ball.1 hx; have h2 := mem_ball.1 hz
    linarith
  have hd0 := dist_nonneg (x := x) (y := z)
  have : dist x z ≤ dist x z ^ (α : ℝ) := by
    by_cases h0 : dist x z = 0
    · rw [h0]; exact Real.rpow_nonneg le_rfl _
    · have := Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hd0 (Ne.symm h0)) hd
        (show (α : ℝ) ≤ 1 by exact_mod_cast hα1)
      rwa [Real.rpow_one] at this
  calc dist (φ x) (φ z) ≤ S * dist x z := h1
    _ ≤ S * dist x z ^ (α : ℝ) := mul_le_mul_of_nonneg_left this S.coe_nonneg

/-- Difference quotient in the direction `e` with step `h`. -/
noncomputable def dq (e : R7) (h : ℝ) (φ : R7 → G) (x : R7) : G := h⁻¹ • (φ (x + h • e) - φ x)

theorem Nice.dq_norm_le (hN : Nice α φ c ρ S H) {e : R7} (he : ‖e‖ ≤ 1) {h : ℝ} (hh : 0 < h)
    (hρ : ρ' + h ≤ ρ) {x : R7} (hx : x ∈ ball c ρ') : ‖dq e h φ x‖ ≤ S := by
  have hx' : x + h • e ∈ ball c ρ := by
    rw [mem_ball_iff_norm] at hx ⊢
    have : ‖x + h • e - c‖ ≤ ‖x - c‖ + h * ‖e‖ := by
      calc ‖x + h • e - c‖ = ‖(x - c) + h • e‖ := by congr 1; abel
        _ ≤ ‖x - c‖ + ‖h • e‖ := norm_add_le _ _
        _ = ‖x - c‖ + h * ‖e‖ := by rw [norm_smul, Real.norm_of_nonneg hh.le]
    nlinarith
  have hx0 : x ∈ ball c ρ := ball_subset_ball (by linarith) hx
  have h1 := hN.lip.dist_le_mul _ hx' _ hx0
  rw [dist_eq_norm, dist_eq_norm] at h1
  have h2 : ‖x + h • e - x‖ ≤ h := by
    have : x + h • e - x = h • e := by abel
    rw [this, norm_smul, Real.norm_of_nonneg hh.le]; nlinarith
  unfold dq
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hh.le]
  calc h⁻¹ * ‖φ (x + h • e) - φ x‖ ≤ h⁻¹ * (S * h) := by
        gcongr; exact h1.trans (by gcongr)
    _ = S := by field_simp


theorem ball_shift {e : R7} (he : ‖e‖ ≤ 1) {h : ℝ} (hh : 0 < h) {x c : R7} {ρ' ρ : ℝ}
    (hρ : ρ' + h ≤ ρ) (hx : x ∈ ball c ρ') {t : ℝ} (ht : t ∈ Icc 0 h) : x + t • e ∈ ball c ρ := by
  rw [mem_ball_iff_norm] at hx ⊢
  have : ‖x + t • e - c‖ ≤ ‖x - c‖ + t * ‖e‖ := by
    calc ‖x + t • e - c‖ = ‖(x - c) + t • e‖ := by congr 1; abel
      _ ≤ ‖x - c‖ + ‖t • e‖ := norm_add_le _ _
      _ = ‖x - c‖ + t * ‖e‖ := by rw [norm_smul, Real.norm_of_nonneg ht.1]
  nlinarith [ht.1, ht.2, norm_nonneg e]

theorem Nice.dq_holder (hN : Nice α φ c ρ S H) {e : R7} (he : ‖e‖ ≤ 1) {h : ℝ} (hh : 0 < h)
    (hρ : ρ' + h ≤ ρ) {x z : R7} (hx : x ∈ ball c ρ') (hz : z ∈ ball c ρ') :
    ‖dq e h φ x - dq e h φ z‖ ≤ H * dist x z ^ (α : ℝ) := by
  set g : ℝ → G := fun t => φ (x + t • e) - φ (z + t • e) with hg
  have hder : ∀ t ∈ Icc 0 h, HasDerivWithinAt g
      (fderiv ℝ φ (x + t • e) e - fderiv ℝ φ (z + t • e) e) (Icc 0 h) t := by
    intro t ht
    have hx1 := ball_shift he hh hρ hx ht
    have hz1 := ball_shift he hh hρ hz ht
    have d1 : HasDerivAt (fun t : ℝ => x + t • e) e t := by
      simpa using ((hasDerivAt_id t).smul_const e).const_add x
    have d2 : HasDerivAt (fun t : ℝ => z + t • e) e t := by
      simpa using ((hasDerivAt_id t).smul_const e).const_add z
    have f1 := ((hN.1 _ hx1).differentiableAt (isOpen_ball.mem_nhds hx1)).hasFDerivAt.comp_hasDerivAt t d1
    have f2 := ((hN.1 _ hz1).differentiableAt (isOpen_ball.mem_nhds hz1)).hasFDerivAt.comp_hasDerivAt t d2
    exact (f1.sub f2).hasDerivWithinAt
  have hb : ∀ t ∈ Icc 0 h, ‖fderiv ℝ φ (x + t • e) e - fderiv ℝ φ (z + t • e) e‖ ≤
      H * dist x z ^ (α : ℝ) := by
    intro t ht
    have hx1 := ball_shift he hh hρ hx ht
    have hz1 := ball_shift he hh hρ hz ht
    have h1 := hN.2.2.dist_le hx1 hz1
    rw [dist_eq_norm] at h1
    have h2 : dist (x + t • e) (z + t • e) = dist x z := dist_add_right _ _ _
    rw [h2] at h1
    rw [← sub_apply]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    calc _ ≤ ‖fderiv ℝ φ (x + t • e) - fderiv ℝ φ (z + t • e)‖ * 1 :=
          mul_le_mul_of_nonneg_left he (norm_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact h1
  have hmv := (convex_Icc (0 : ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le hder hb
    (left_mem_Icc.2 hh.le) (right_mem_Icc.2 hh.le)
  have e1 : dq e h φ x - dq e h φ z = h⁻¹ • (g h - g 0) := by
    simp only [dq, hg, zero_smul, add_zero]; rw [← smul_sub]; congr 1; abel
  rw [e1, norm_smul, norm_inv, Real.norm_of_nonneg hh.le]
  have : ‖g h - g 0‖ ≤ H * dist x z ^ (α : ℝ) * h := by
    simpa [Real.norm_of_nonneg hh.le] using hmv
  calc h⁻¹ * ‖g h - g 0‖ ≤ h⁻¹ * (H * dist x z ^ (α : ℝ) * h) := by gcongr
    _ = _ := by field_simp

theorem hasFDerivAt_dq {e : R7} {h : ℝ} {x : R7} (h1 : DifferentiableAt ℝ φ (x + h • e))
    (h2 : DifferentiableAt ℝ φ x) :
    HasFDerivAt (dq e h φ) (h⁻¹ • (fderiv ℝ φ (x + h • e) - fderiv ℝ φ x)) x := by
  have d1 : HasFDerivAt (fun x : R7 => x + h • e) (ContinuousLinearMap.id ℝ R7) x :=
    (hasFDerivAt_id x).add_const _
  have := ((h1.hasFDerivAt.comp x d1).sub h2.hasFDerivAt).const_smul h⁻¹
  simp only [ContinuousLinearMap.comp_id] at this
  exact this.congr_of_eventuallyEq (Eventually.of_forall fun y => by simp [dq])

/-- Hölder bound for a bilinear (operator-application) product. -/
theorem holder_clm_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {L : R7 → X →L[ℝ] Y} {w : R7 → X} {s : Set R7}
    {CL Cw ML Mw : ℝ≥0} (hL : HolderOnWith CL α L s) (hw : HolderOnWith Cw α w s)
    (hML : ∀ x ∈ s, ‖L x‖ ≤ ML) (hMw : ∀ x ∈ s, ‖w x‖ ≤ Mw) :
    HolderOnWith (CL * Mw + ML * Cw) α (fun x => L x (w x)) s := by
  refine SchauderAux.holderOnWith_of_dist_le fun x hx z hz => ?_
  have h1 := hL.dist_le hx hz
  have h2 := hw.dist_le hx hz
  rw [dist_eq_norm] at h1 h2 ⊢
  have e : L x (w x) - L z (w z) = (L x - L z) (w x) + L z (w x - w z) := by
    simp [map_sub, sub_apply]
  rw [e]
  have t1 : ‖(L x - L z) (w x)‖ ≤ ‖L x - L z‖ * ‖w x‖ := ContinuousLinearMap.le_opNorm _ _
  have t2 : ‖L z (w x - w z)‖ ≤ ‖L z‖ * ‖w x - w z‖ := ContinuousLinearMap.le_opNorm _ _
  have hd : 0 ≤ dist x z ^ (α : ℝ) := by positivity
  have a1 := hMw x hx
  have a2 := hML z hz
  push_cast
  calc _ ≤ ‖L x - L z‖ * ‖w x‖ + ‖L z‖ * ‖w x - w z‖ := (norm_add_le _ _).trans (add_le_add t1 t2)
    _ ≤ (CL * dist x z ^ (α : ℝ)) * Mw + ML * (Cw * dist x z ^ (α : ℝ)) := by
        gcongr
    _ = _ := by ring


theorem tendsto_dq {v : R7 → G} {x : R7} (hv : DifferentiableAt ℝ v x) (e : R7) {h : ℕ → ℝ}
    (hpos : ∀ n, 0 < h n) (hlim : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => dq e (h n) v x) atTop (𝓝 (fderiv ℝ v x e)) := by
  have hd : HasDerivAt (fun t : ℝ => v (x + t • e)) (fderiv ℝ v x e) 0 := by
    have d1 : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add x
    have hv0 : HasFDerivAt v (fderiv ℝ v x) (x + (0:ℝ) • e) := by simpa using hv.hasFDerivAt
    have d1' : HasDerivAt (fun t : ℝ => x + t • e) e 0 := d1
    have := hv0.comp_hasDerivAt (0:ℝ) d1'
    exact this
  have h1 := hd.tendsto_slope_zero
  have h2 : Tendsto h atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => (hpos n).ne'⟩
  refine (h1.comp h2).congr fun n => ?_
  simp [dq]


variable {N R : ℕ}

local notation "VN" => EuclideanSpace ℝ (Fin N)
local notation "WR" => EuclideanSpace ℝ (Fin R)

variable {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G']

theorem holder_shift {f : R7 → G} {s t : Set R7} {C : ℝ≥0} (h : HolderOnWith C α f t) (a : R7)
    (hmap : ∀ x ∈ s, x + a ∈ t) : HolderOnWith C α (fun x => f (x + a)) s := by
  refine SchauderAux.holderOnWith_of_dist_le fun x hx z hz => ?_
  have := h.dist_le (hmap x hx) (hmap z hz)
  rwa [dist_add_right] at this

theorem holder_sum {ι : Type*} (s : Finset ι) {f : ι → R7 → G} {C : ι → ℝ≥0} {t : Set R7}
    (h : ∀ i ∈ s, HolderOnWith (C i) α (f i) t) :
    HolderOnWith (∑ i ∈ s, C i) α (fun x => ∑ i ∈ s, f i x) t := by
  refine SchauderAux.holderOnWith_of_dist_le fun x hx z hz => ?_
  rw [dist_eq_norm, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have := (h i hi).dist_le hx hz
  rwa [dist_eq_norm] at this

theorem holder_sub {f g : R7 → G} {t : Set R7} {C D : ℝ≥0} (hf : HolderOnWith C α f t)
    (hg : HolderOnWith D α g t) : HolderOnWith (C + D) α (fun x => f x - g x) t := by
  refine SchauderAux.holderOnWith_of_dist_le fun x hx z hz => ?_
  have h1 := hf.dist_le hx hz
  have h2 := hg.dist_le hx hz
  rw [dist_eq_norm] at h1 h2 ⊢
  have : f x - g x - (f z - g z) = (f x - f z) - (g x - g z) := by abel
  rw [this]
  push_cast
  nlinarith [norm_sub_le (f x - f z) (g x - g z)]

theorem holder_add {f g : R7 → G} {t : Set R7} {C D : ℝ≥0} (hf : HolderOnWith C α f t)
    (hg : HolderOnWith D α g t) : HolderOnWith (C + D) α (fun x => f x + g x) t := by
  have := holder_sub hf (g := fun x => - g x) (D := D) (by
    refine SchauderAux.holderOnWith_of_dist_le fun x hx z hz => ?_
    have := hg.dist_le hx hz
    rw [dist_eq_norm] at this ⊢
    rwa [show -g x - -g z = -(g x - g z) by abel, norm_neg])
  simpa [sub_neg_eq_add] using this


theorem Nice.dq_holderOn {ψ : R7 → G} {c : R7} {ρ ρ' : ℝ} {S H : ℝ≥0} (hN : Nice α ψ c ρ S H)
    {e : R7} (he : ‖e‖ ≤ 1) {h : ℝ} (hh : 0 < h) (hρ : ρ' + h ≤ ρ) :
    HolderOnWith H α (dq e h ψ) (ball c ρ') :=
  SchauderAux.holderOnWith_of_dist_le fun x hx z hz => by
    rw [dist_eq_norm]; exact hN.dq_holder he hh hρ hx hz

/-- The right-hand side of the difference quotient equation. -/
noncomputable def Gh (e : R7) (h : ℝ) (A E : Fin 7 → R7 → (VN →L[ℝ] WR)) (B : R7 → (VN →L[ℝ] WR))
    (v : R7 → VN) (F : R7 → WR) (x : R7) : WR :=
  dq e h F x - ∑ j, (dq e h (A j) x + dq e h (E j) x) (pd v j (x + h • e)) -
    dq e h B x (v (x + h • e))

theorem Gh_bounds {α : ℝ≥0} (hα1 : α ≤ 1) {y : R7} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 8) {e : R7}
    (he : ‖e‖ ≤ 1) {A E : Fin 7 → R7 → (VN →L[ℝ] WR)} {B : R7 → (VN →L[ℝ] WR)} {v : R7 → VN}
    {F : R7 → WR} {S H : ℝ≥0}
    (hA : ∀ j, Nice α (A j) y (4 * r) S H) (hE : ∀ j, Nice α (E j) y (4 * r) S H)
    (hB : Nice α B y (4 * r) S H) (hF : Nice α F y (4 * r) S H) (hv : Nice α v y (4 * r) S H)
    {h : ℝ} (hh : 0 < h) (hhr : h ≤ r) :
    (∀ x ∈ ball y (2 * r), ‖Gh e h A E B v F x‖ ≤
        ((S + 7 * (2 * S * S) + S * (‖v y‖₊ + S) : ℝ≥0) : ℝ)) ∧
      HolderOnWith (H + 7 * (2 * H * S + 2 * S * H) + (H * (‖v y‖₊ + S) + S * S))
        α (Gh e h A E B v F) (ball y (2 * r)) := by
  have hρ : (2 * r) + h ≤ 4 * r := by linarith
  have hsh : ∀ x ∈ ball y (2 * r), x + h • e ∈ ball y (4 * r) := fun x hx =>
    ball_shift he hh hρ hx ⟨hh.le, le_rfl⟩
  have hr4 : 4 * r ≤ 1 / 2 := by linarith
  -- pieces
  have f1 : HolderOnWith H α (dq e h F) (ball y (2 * r)) := hF.dq_holderOn he hh hρ
  have wH : ∀ j, HolderOnWith H α (fun x => pd v j (x + h • e)) (ball y (2 * r)) := fun j => by
    have h1 := holderOnWith_pd_of_fderiv hv.2.2 j
    exact holder_shift h1 _ hsh
  have wB : ∀ j, ∀ x ∈ ball y (2 * r), ‖pd v j (x + h • e)‖ ≤ S := fun j x hx =>
    (norm_pd_le v j _).trans (hv.2.1 _ (hsh x hx))
  have f2 : ∀ j, HolderOnWith (2 * H * S + 2 * S * H) α
      (fun x => (dq e h (A j) x + dq e h (E j) x) (pd v j (x + h • e))) (ball y (2 * r)) := fun j => by
    have hL := holder_add (hA j |>.dq_holderOn he hh hρ) (hE j |>.dq_holderOn he hh hρ)
    have := holder_clm_apply hL (wH j) (ML := 2 * S) (Mw := S)
      (fun x hx => by
        have a := (hA j).dq_norm_le he hh hρ hx
        have b := (hE j).dq_norm_le he hh hρ hx
        calc _ ≤ ‖dq e h (A j) x‖ + ‖dq e h (E j) x‖ := norm_add_le _ _
          _ ≤ ((2 * S : ℝ≥0) : ℝ) := by push_cast; linarith)
      (wB j)
    exact this.mono_const (le_of_eq (by ring))
  have f2s := holder_sum Finset.univ (fun j _ => f2 j)
  have vB : ∀ x ∈ ball y (2 * r), ‖v (x + h • e)‖ ≤ ((‖v y‖₊ + S : ℝ≥0) : ℝ) := fun x hx => by
    have := hv.norm_le (by linarith) (hsh x hx)
    simpa using this
  have vH : HolderOnWith S α (fun x => v (x + h • e)) (ball y (2 * r)) :=
    holder_shift (hv.holder hr4 hα1) _ hsh
  have f3 := holder_clm_apply (hB.dq_holderOn he hh hρ) vH (ML := S) (Mw := ‖v y‖₊ + S)
    (fun x hx => hB.dq_norm_le he hh hρ hx) vB
  have hG := holder_sub (holder_sub f1 f2s) f3
  refine ⟨fun x hx => ?_, ?_⟩
  · unfold Gh
    have n1 := hF.dq_norm_le he hh hρ hx
    have n3 : ‖dq e h B x (v (x + h • e))‖ ≤ S * (‖v y‖₊ + S) := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      have := hB.dq_norm_le he hh hρ hx
      have := vB x hx
      push_cast at *
      gcongr
    have n2 : ‖∑ j, (dq e h (A j) x + dq e h (E j) x) (pd v j (x + h • e))‖ ≤
        7 * (2 * S * S) := by
      refine (norm_sum_le _ _).trans ?_
      have : ∀ j ∈ (Finset.univ : Finset (Fin 7)),
          ‖(dq e h (A j) x + dq e h (E j) x) (pd v j (x + h • e))‖ ≤ 2 * S * S := fun j _ => by
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        have a := (hA j).dq_norm_le he hh hρ hx
        have b := (hE j).dq_norm_le he hh hρ hx
        have c := wB j x hx
        have : ‖dq e h (A j) x + dq e h (E j) x‖ ≤ 2 * S :=
          (norm_add_le _ _).trans (by linarith)
        calc _ ≤ (2 * (S : ℝ)) * S := mul_le_mul this c (norm_nonneg _) (by positivity)
          _ = _ := by ring
      refine (Finset.sum_le_sum this).trans ?_
      simp
    push_cast
    calc _ ≤ ‖dq e h F x - ∑ j, (dq e h (A j) x + dq e h (E j) x) (pd v j (x + h • e))‖ +
          ‖dq e h B x (v (x + h • e))‖ := norm_sub_le _ _
      _ ≤ (‖dq e h F x‖ + ‖∑ j, (dq e h (A j) x + dq e h (E j) x) (pd v j (x + h • e))‖) +
          ‖dq e h B x (v (x + h • e))‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ _ := by push_cast at n1 n2 n3 ⊢; linarith
  · have hc : (H + ∑ _j : Fin 7, (2 * H * S + 2 * S * H)) + (H * (‖v y‖₊ + S) + S * S) =
        H + 7 * (2 * H * S + 2 * S * H) + (H * (‖v y‖₊ + S) + S * S) := by
      simp [Finset.sum_const]; ring
    unfold Gh
    rw [← hc]
    exact hG



theorem pd_dq {v : R7 → G} {e : R7} {h : ℝ} {x : R7} (h1 : DifferentiableAt ℝ v (x + h • e))
    (h2 : DifferentiableAt ℝ v x) (j : Fin 7) :
    pd (dq e h v) j x = h⁻¹ • (pd v j (x + h • e) - pd v j x) := by
  unfold pd
  rw [(hasFDerivAt_dq h1 h2).fderiv]
  simp

theorem dq_equation {A E : Fin 7 → R7 → (VN →L[ℝ] WR)} {B : R7 → (VN →L[ℝ] WR)} {v : R7 → VN}
    {F : R7 → WR} {e : R7} {h : ℝ} {x : R7} (h1 : DifferentiableAt ℝ v (x + h • e))
    (h2 : DifferentiableAt ℝ v x)
    (hx : ∑ j, (A j x + E j x) (pd v j x) + B x (v x) = F x)
    (hx' : ∑ j, (A j (x + h • e) + E j (x + h • e)) (pd v j (x + h • e)) +
      B (x + h • e) (v (x + h • e)) = F (x + h • e)) :
    ∑ j, (A j x + E j x) (pd (dq e h v) j x) + B x (dq e h v x) = Gh e h A E B v F x := by
  simp only [pd_dq h1 h2, Gh, dq]
  have t : ∀ j, (A j x + E j x) (h⁻¹ • (pd v j (x + h • e) - pd v j x)) =
      h⁻¹ • ((A j (x + h • e) + E j (x + h • e)) (pd v j (x + h • e))) -
      h⁻¹ • ((A j x + E j x) (pd v j x)) -
      (h⁻¹ • (A j (x + h • e) - A j x) + h⁻¹ • (E j (x + h • e) - E j x)) (pd v j (x + h • e)) := by
    intro j
    simp only [map_smul, map_sub, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, map_add]
    module
  simp only [t, Finset.sum_sub_distrib, ← Finset.smul_sum]
  have : F (x + h • e) - F x = (∑ j, (A j (x + h • e) + E j (x + h • e)) (pd v j (x + h • e)) +
      B (x + h • e) (v (x + h • e))) - (∑ j, (A j x + E j x) (pd v j x) + B x (v x)) := by
    rw [hx, hx']
  rw [← smul_sub] at *
  have e2 : h⁻¹ • (F (x + h • e) - F x) = h⁻¹ • ((∑ j, (A j (x + h • e) + E j (x + h • e)) (pd v j (x + h • e)) +
      B (x + h • e) (v (x + h • e))) - (∑ j, (A j x + E j x) (pd v j x) + B x (v x))) := by
    rw [this]
  rw [e2]
  simp only [map_smul, map_sub, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply]
  module



theorem dq_fderiv_holder {α : ℝ≥0} {y : R7} {r : ℝ} {e : R7} (he : ‖e‖ ≤ 1) {v : R7 → VN}
    {S H : ℝ≥0} (hv : Nice α v y (4 * r) S H) {h : ℝ} (hh : 0 < h) (hhr : h ≤ r) (hr : 0 < r) :
    HolderOnWith (2 * H * h⁻¹ : ℝ).toNNReal α (fderiv ℝ (dq e h v)) (ball y (2 * r)) := by
  have hρ : (2 * r) + h ≤ 4 * r := by linarith
  have hsh : ∀ x ∈ ball y (2 * r), x + h • e ∈ ball y (4 * r) := fun x hx =>
    ball_shift he hh hρ hx ⟨hh.le, le_rfl⟩
  have hs : ball y (2 * r) ⊆ ball y (4 * r) := ball_subset_ball (by linarith)
  have hdv : ∀ x ∈ ball y (4 * r), DifferentiableAt ℝ v x := fun x hx =>
    (hv.1 x hx).differentiableAt (isOpen_ball.mem_nhds hx)
  refine SchauderAux.holderOnWith_of_dist_le fun x hx z hz => ?_
  rw [(hasFDerivAt_dq (hdv _ (hsh x hx)) (hdv x (hs hx))).fderiv,
    (hasFDerivAt_dq (hdv _ (hsh z hz)) (hdv z (hs hz))).fderiv, dist_eq_norm]
  have h1 := hv.2.2.dist_le (hsh x hx) (hsh z hz)
  have h2 := hv.2.2.dist_le (hs hx) (hs hz)
  rw [dist_eq_norm, dist_add_right] at h1
  rw [dist_eq_norm] at h2
  rw [Real.coe_toNNReal _ (by positivity)]
  have key : h⁻¹ • (fderiv ℝ v (x + h • e) - fderiv ℝ v x) - h⁻¹ • (fderiv ℝ v (z + h • e) - fderiv ℝ v z) =
      h⁻¹ • ((fderiv ℝ v (x + h • e) - fderiv ℝ v x) - (fderiv ℝ v (z + h • e) - fderiv ℝ v z)) :=
    (smul_sub _ _ _).symm
  refine (congrArg norm key).trans_le ?_
  have : fderiv ℝ v (x + h • e) - fderiv ℝ v x - (fderiv ℝ v (z + h • e) - fderiv ℝ v z) =
      (fderiv ℝ v (x + h • e) - fderiv ℝ v (z + h • e)) - (fderiv ℝ v x - fderiv ℝ v z) := by abel
  rw [this, norm_smul, norm_inv, Real.norm_of_nonneg hh.le]
  have hd := dist_eq_norm x z
  have := norm_sub_le (fderiv ℝ v (x + h • e) - fderiv ℝ v (z + h • e)) (fderiv ℝ v x - fderiv ℝ v z)
  push_cast at *
  calc h⁻¹ * ‖(fderiv ℝ v (x + h • e) - fderiv ℝ v (z + h • e)) - (fderiv ℝ v x - fderiv ℝ v z)‖
      ≤ h⁻¹ * (H * dist x z ^ (α : ℝ) + H * dist x z ^ (α : ℝ)) := by
        gcongr
        linarith
    _ = _ := by ring

theorem dq_contDiffOn {α : ℝ≥0} (hα : 0 < α) {y : R7} {r : ℝ} {e : R7} (he : ‖e‖ ≤ 1) {v : R7 → VN}
    {S H : ℝ≥0} (hv : Nice α v y (4 * r) S H) {h : ℝ} (hh : 0 < h) (hhr : h ≤ r) (hr : 0 < r) :
    ContDiffOn ℝ 1 (dq e h v) (ball y (2 * r)) := by
  have hρ : (2 * r) + h ≤ 4 * r := by linarith
  have hsh : ∀ x ∈ ball y (2 * r), x + h • e ∈ ball y (4 * r) := fun x hx =>
    ball_shift he hh hρ hx ⟨hh.le, le_rfl⟩
  have hmem : ∀ x ∈ ball y (2 * r), ball y (2 * r) ⊆ ball y (4 * r) → x ∈ ball y (4 * r) :=
    fun x hx hs => hs hx
  have hs : ball y (2 * r) ⊆ ball y (4 * r) := ball_subset_ball (by
    have : 0 ≤ r := by linarith [hh]
    linarith)
  have hdv : ∀ x ∈ ball y (4 * r), DifferentiableAt ℝ v x := fun x hx =>
    (hv.1 x hx).differentiableAt (isOpen_ball.mem_nhds hx)
  have : (1 : WithTop ℕ∞) = 0 + 1 := by norm_num
  rw [this, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
  refine ⟨fun x hx => (hasFDerivAt_dq (hdv _ (hsh x hx)) (hdv x (hs hx))).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [contDiffOn_zero]
  exact (dq_fderiv_holder he hv hh hhr hr).continuousOn hα


/-- Limit passage: bounded difference quotients in `C^{1,α}` give `∂ₑ v ∈ C^{1,α}`. -/
theorem limit_C1 [FiniteDimensional ℝ G] {α : ℝ≥0} (hα : 0 < α) {v : R7 → G} {y : R7} {r : ℝ} (e : R7)
    (hv : DifferentiableOn ℝ v (ball y r)) {h : ℕ → ℝ} (hpos : ∀ n, 0 < h n)
    (hlim : Tendsto h atTop (𝓝 0))
    (hC1 : ∀ n, ContDiffOn ℝ 1 (dq e (h n) v) (ball y r)) {C : ℝ≥0}
    (hb : ∀ n, (∀ x ∈ ball y r, ‖dq e (h n) v x‖ ≤ C ∧ ‖fderiv ℝ (dq e (h n) v) x‖ ≤ C) ∧
      HolderOnWith C α (fderiv ℝ (dq e (h n) v)) (ball y r)) :
    ContDiffOn ℝ 1 (fun x => fderiv ℝ v x e) (ball y r) ∧
      HolderOnWith C α (fderiv ℝ (fun x => fderiv ℝ v x e)) (ball y r) := by
  obtain ⟨φ, w, hφ, hw1, hwu, hwd⟩ := exists_subseq_R7 (isOpen_ball (x := y) (ε := r)) hα
    (fun n => dq e (h n) v) hC1 (fun K hK _ => ⟨C, fun n => ⟨fun x hx => (hb n).1 x (hK hx),
      (hb n).2.mono hK⟩⟩)
  have hpt : EqOn w (fun x => fderiv ℝ v x e) (ball y r) := fun x hx => by
    have h1 := hwu.tendsto_at hx
    have h2 := (tendsto_dq ((hv x hx).differentiableAt (isOpen_ball.mem_nhds hx)) e hpos hlim).comp
      hφ.tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  have hU : IsOpen (ball y r) := isOpen_ball
  have hfd : EqOn (fderiv ℝ (fun x => fderiv ℝ v x e)) (fderiv ℝ w) (ball y r) := fun x hx =>
    Filter.EventuallyEq.fderiv_eq
      (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) (fun z hz => (hpt hz).symm))
  refine ⟨hw1.congr fun x hx => (hpt hx).symm, ?_⟩
  refine SchauderAux.holderOnWith_of_dist_le fun x hx z hz => ?_
  rw [hfd hx, hfd hz]
  have t1 := hwd.tendsto_at hx
  have t2 := hwd.tendsto_at hz
  have hl : Tendsto (fun n => dist (fderiv ℝ (dq e (h (φ n)) v) x) (fderiv ℝ (dq e (h (φ n)) v) z))
      atTop (𝓝 (dist (fderiv ℝ w x) (fderiv ℝ w z))) := t1.dist t2
  exact le_of_tendsto hl (Eventually.of_forall fun n => (hb (φ n)).2.dist_le hx hz)




/-- A `C^{1,α}` function is `Nice` on a small ball around any point of the open set. -/
theorem HC.exists_nice {U : Set R7} (hU : IsOpen U) {φ : R7 → G} (h : HC α 1 U φ) {y : R7}
    (hy : y ∈ U) :
    ∃ R0 > 0, R0 ≤ 1 ∧ ball y R0 ⊆ U ∧ ∃ S H : ℝ≥0, Nice α φ y R0 S H := by
  choose r hr hrU C hC using fun j => (h.2 j).2 y hy
  obtain ⟨r0, hr0, hle⟩ : ∃ r0 > 0, ∀ j, r0 ≤ r j :=
    ⟨Finset.univ.inf' Finset.univ_nonempty r, (Finset.lt_inf'_iff _).2 fun j _ => hr j,
      fun j => Finset.inf'_le _ (Finset.mem_univ j)⟩
  set R0 := min r0 1 with hR0
  have hR0pos : 0 < R0 := lt_min hr0 one_pos
  have hR01 : R0 ≤ 1 := min_le_right _ _
  have hsub : ∀ j, ball y R0 ⊆ ball y (r j) := fun j =>
    ball_subset_ball ((min_le_left _ _).trans (hle j))
  have hballU : ball y R0 ⊆ U := (hsub 0).trans (hrU 0)
  set C' : ℝ≥0 := ∑ j, C j with hC'
  have hCj : ∀ j, HolderOnWith C' α (pd φ j) (ball y R0) := fun j =>
    ((hC j).mono (hsub j)).mono_const
      (Finset.single_le_sum (f := C) (fun _ _ => by positivity) (Finset.mem_univ j))
  refine ⟨R0, hR0pos, hR01, hballU, ∑ j, (‖pd φ j y‖₊ + C'), 7 * C',
    h.1.mono hballU, fun x hx => ?_, holderOnWith_fderiv_of_pd hCj⟩
  refine (norm_clm_le_sum_single (fderiv ℝ φ x)).trans ?_
  push_cast
  refine Finset.sum_le_sum fun j _ => ?_
  exact norm_le_of_holder hR01 (hCj j) hx

theorem HC.exists_nice_fam {U : Set R7} (hU : IsOpen U) {φ : Fin 7 → R7 → G}
    (h : ∀ j, HC α 1 U (φ j)) {y : R7} (hy : y ∈ U) :
    ∃ R0 > 0, R0 ≤ 1 ∧ ball y R0 ⊆ U ∧ ∃ S H : ℝ≥0, ∀ j, Nice α (φ j) y R0 S H := by
  choose R0 hR0 hR01 hU' S H hN using fun j => (h j).exists_nice hU hy
  refine ⟨Finset.univ.inf' Finset.univ_nonempty R0, (Finset.lt_inf'_iff _).2 fun j _ => hR0 j,
    (Finset.inf'_le _ (Finset.mem_univ 0)).trans (hR01 0),
    ((ball_subset_ball (Finset.inf'_le _ (Finset.mem_univ 0))).trans (hU' 0)), ∑ j, S j, ∑ j, H j,
    fun j => (hN j).mono (Finset.inf'_le _ (Finset.mem_univ j))
      (Finset.single_le_sum (f := S) (fun _ _ => by positivity) (Finset.mem_univ j))
      (Finset.single_le_sum (f := H) (fun _ _ => by positivity) (Finset.mem_univ j))⟩

/-- Smallness at small scales: `T ρ`, `T ρ^{1+α}`, `T ρ^α` are all `≤ Lam` for `ρ ≤ δ`. -/
theorem small_scale (hα : 0 < α) (hα1 : α ≤ 1) {Lam : ℝ} (hL : 0 < Lam) (T : ℝ≥0) :
    ∃ δ > 0, δ ≤ 1 ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ δ →
      (T : ℝ) * ρ ≤ Lam ∧ (T : ℝ) * ρ ^ ((1 : ℝ) + α) ≤ Lam ∧ (T : ℝ) * ρ ^ (α : ℝ) ≤ Lam := by
  have hT : (0 : ℝ) ≤ T := T.coe_nonneg
  have hq : 0 < Lam / (T + 1) := by positivity
  have hαp : (0 : ℝ) < α := by exact_mod_cast hα
  refine ⟨min 1 ((Lam / (T + 1)) ^ (1 / (α : ℝ))), lt_min one_pos (by positivity), min_le_left _ _,
    fun ρ hρ hρδ => ?_⟩
  have hρ1 : ρ ≤ 1 := hρδ.trans (min_le_left _ _)
  have hρq : ρ ≤ (Lam / (T + 1)) ^ (1 / (α : ℝ)) := hρδ.trans (min_le_right _ _)
  have h1 : ρ ^ (α : ℝ) ≤ Lam / (T + 1) := by
    calc ρ ^ (α : ℝ) ≤ ((Lam / (T + 1)) ^ (1 / (α : ℝ))) ^ (α : ℝ) :=
          Real.rpow_le_rpow hρ.le hρq hαp.le
      _ = Lam / (T + 1) := by
          rw [← Real.rpow_mul hq.le, one_div, inv_mul_cancel₀ hαp.ne', Real.rpow_one]
  have h2 : (T : ℝ) * ρ ^ (α : ℝ) ≤ Lam := by
    calc (T : ℝ) * ρ ^ (α : ℝ) ≤ T * (Lam / (T + 1)) := by gcongr
      _ = Lam * (T / (T + 1)) := by ring
      _ ≤ Lam * 1 := by gcongr; rw [div_le_one (by positivity)]; linarith
      _ = Lam := mul_one _
  have h3 : ρ ≤ ρ ^ (α : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (show (α : ℝ) ≤ 1 by exact_mod_cast hα1)
    rwa [Real.rpow_one] at this
  have h4 : ρ ^ ((1 : ℝ) + α) ≤ ρ ^ (α : ℝ) := by
    rw [Real.rpow_add hρ, Real.rpow_one]
    have : 0 ≤ ρ ^ (α : ℝ) := by positivity
    nlinarith
  refine ⟨?_, ?_, h2⟩
  · calc (T : ℝ) * ρ ≤ T * ρ ^ (α : ℝ) := by gcongr
      _ ≤ Lam := h2
  · calc (T : ℝ) * ρ ^ ((1 : ℝ) + α) ≤ T * ρ ^ (α : ℝ) := by gcongr
      _ ≤ Lam := h2

end
end Existence
end EinsteinSmallDiameter
