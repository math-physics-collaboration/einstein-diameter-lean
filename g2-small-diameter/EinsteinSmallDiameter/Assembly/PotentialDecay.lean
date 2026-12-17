import EinsteinSmallDiameter.Assembly.PotentialDecayLine
import TauCeti.Analysis.InnerProductSpace.Laplacian.Projection
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Harmonic.IteratedFDeriv

open MeasureTheory Real Set Filter Topology Metric InnerProductSpace Laplacian
open EinsteinSmallDiameter.Assembly.Potentials

namespace EinsteinSmallDiameter.Assembly.PotentialDecay

/-- `s(Y) = Y₀² + Y₁² = ρ²`. -/
def sRho (Y : E3) : ℝ := Y 0 ^ 2 + Y 1 ^ 2

theorem sRho_eq (Y : E3) : sRho Y = rhoAx Y ^ 2 := (rho_sq Y).symm

theorem contDiff_sRho : ContDiff ℝ 2 sRho := by
  unfold sRho
  have h0 : ContDiff ℝ 2 (fun Y : E3 => Y 0) := (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ 2 (fun Y : E3 => Y 1) := (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).contDiff
  exact (h0.pow 2).add (h1.pow 2)

theorem laplacian_sRho (Y : E3) : Δ sRho Y = 4 := by
  have e : sRho = fun y : E3 => (inner ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) y) ^ 2 +
      (inner ℝ (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) y) ^ 2 := by
    funext y; simp [sRho, EuclideanSpace.inner_single_left]
  have h := ContDiffAt.laplacian_add (x := Y)
    (TauCeti.contDiff_inner_sq (n := 2) (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).contDiffAt
    (TauCeti.contDiff_inner_sq (n := 2) (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).contDiffAt
  rw [e]
  refine h.trans ?_
  simp [TauCeti.laplacian_inner_sq]
  norm_num



open Gradient in
theorem gradient_sRho (Y : E3) :
    ∇ sRho Y = (2 * Y 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      (2 * Y 1) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
  have h0 : HasGradientAt (fun y : E3 => (fun t : ℝ => t ^ 2) (y 0))
      ((2 * Y 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) Y := by
    have := hasDerivAt_pow 2 (Y 0)
    simpa using HasDerivAt.hasGradientAt_comp_apply (i := (0 : Fin 3)) (x := Y) this
  have h1 : HasGradientAt (fun y : E3 => (fun t : ℝ => t ^ 2) (y 1))
      ((2 * Y 1) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) Y := by
    have := hasDerivAt_pow 2 (Y 1)
    simpa using HasDerivAt.hasGradientAt_comp_apply (i := (1 : Fin 3)) (x := Y) this
  have d0 : DifferentiableAt ℝ (fun y : E3 => (fun t : ℝ => t ^ 2) (y 0)) Y :=
    h0.differentiableAt
  have d1 : DifferentiableAt ℝ (fun y : E3 => (fun t : ℝ => t ^ 2) (y 1)) Y :=
    h1.differentiableAt
  have := TauCeti.gradient_add d0 d1
  rw [h0.gradient, h1.gradient] at this
  exact this

open Gradient in
theorem norm_gradient_sRho_sq (Y : E3) : ‖∇ sRho Y‖ ^ 2 = 4 * sRho Y := by
  rw [gradient_sRho, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp [sRho]
  linarith [sq_abs (Y 0), sq_abs (Y 1)]

theorem harmonicAt_log_sRho (Y : E3) (h : sRho Y ≠ 0) :
    HarmonicAt (fun Y : E3 => Real.log (sRho Y)) Y := by
  have hcd : ∀ y : E3, sRho y ≠ 0 → ContDiffAt ℝ 2 (fun Y : E3 => Real.log (sRho Y)) y := fun y hy =>
    (Real.contDiffAt_log.mpr hy).comp y contDiff_sRho.contDiffAt
  refine ⟨hcd Y h, ?_⟩
  filter_upwards [contDiff_sRho.continuous.continuousAt.eventually_ne h] with y hy
  rw [ContDiffAt.laplacian_log contDiff_sRho.contDiffAt hy, laplacian_sRho, norm_gradient_sRho_sq]
  field_simp
  ring_nf
  simp



/-- The function whose derivatives are estimated (the statement of `arrayPot_osc_decay`). -/
noncomputable def Uf (Y : E3) : ℝ :=
  arrayPot Y - (2 * Real.log (rhoAx Y / 4) + 2 * Real.eulerMascheroniConstant)

theorem rhoAx_charge {X : E3} (hX : X ∈ charges) : rhoAx X = 0 := by
  obtain ⟨j, rfl⟩ := hX
  unfold rhoAx ez
  simp

theorem Uf_eq (Y : E3) (h : 0 < rhoAx Y) :
    Uf Y = arrayPot Y - Real.log (sRho Y) + (2 * Real.log 4 - 2 * Real.eulerMascheroniConstant) := by
  unfold Uf
  rw [sRho_eq, Real.log_pow, Real.log_div h.ne' (by norm_num)]
  push_cast
  ring

theorem continuous_rhoAx : Continuous rhoAx := by
  unfold rhoAx; fun_prop

theorem harmonicAt_Uf (Y : E3) (h : 0 < rhoAx Y) : HarmonicAt Uf Y := by
  have hY : Y ∉ charges := fun hc => by have := rhoAx_charge hc; linarith
  have h1 : HarmonicAt arrayPot Y := harmonicOnNhd_arrayPot Y hY
  have hs : sRho Y ≠ 0 := by rw [sRho_eq]; positivity
  have h2 := harmonicAt_log_sRho Y hs
  have h3 := (h1.sub h2).add (harmonicAt_const (2 * Real.log 4 - 2 * Real.eulerMascheroniConstant))
  refine (harmonicAt_congr_nhds ?_).2 h3
  filter_upwards [continuous_rhoAx.continuousAt.eventually (lt_mem_nhds h)] with y hy
  exact Uf_eq y hy

/-- Pointwise exponential decay of the oscillating part, `ρ ≥ 1/4`. -/
theorem abs_Uf_le (Y : E3) (hY : 1 / 4 ≤ rhoAx Y) :
    |Uf Y| ≤ (2 * Cpois / π) * Real.exp (-(π * rhoAx Y)) := by
  have hρ : 0 < rhoAx Y := by linarith
  -- reduce to `|z| ≤ 1` by periodicity
  set k : ℤ := ⌊(Y 2 + 1) / 2⌋ with hk
  set Y' : E3 := Y - k • ((2 : ℝ) • ez) with hY'
  have hper : arrayPot Y' = arrayPot Y := by
    have : Function.Periodic arrayPot ((2 : ℝ) • ez) := arrayPot_periodic
    exact this.sub_zsmul_eq k
  have h0 : Y' 0 = Y 0 := by simp [hY', ez]
  have h1 : Y' 1 = Y 1 := by simp [hY', ez]
  have h2 : Y' 2 = Y 2 - 2 * k := by simp [hY', ez]; ring
  have hr : rhoAx Y' = rhoAx Y := by unfold rhoAx; rw [h0, h1]
  have hz : |Y' 2| ≤ 1 := by
    rw [h2, abs_le]
    have a := Int.floor_le ((Y 2 + 1) / 2)
    have b := Int.lt_floor_add_one ((Y 2 + 1) / 2)
    constructor <;> linarith
  have hline := arrayPot_line Y' (Y' 2)
  simp only [sub_self, zero_smul, add_zero] at hline
  rw [hr] at hline
  have hP : arrayPot Y = Phi (rhoAx Y) (Y' 2) := by rw [← hper, hline]; unfold Phi; simp only [add_zero]
  have := abs_uu_le_exp (Y' 2) hz (rhoAx Y) hY
  unfold Uf
  rw [hP]
  exact this



theorem rhoAx_ge (X y : E3) : rhoAx X - ‖y - X‖ ≤ rhoAx y := by
  set vX : EuclideanSpace ℝ (Fin 2) := !₂[X 0, X 1] with hvX
  set vy : EuclideanSpace ℝ (Fin 2) := !₂[y 0, y 1] with hvy
  have n1 : ∀ Y : E3, rhoAx Y = ‖(!₂[Y 0, Y 1] : EuclideanSpace ℝ (Fin 2))‖ := by
    intro Y
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [rhoAx]
  have n2 : ‖vX - vy‖ ≤ ‖y - X‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_three]
    apply Real.sqrt_le_sqrt
    simp [hvX, hvy]
    nlinarith [sq_nonneg (y 2 - X 2), sq_abs (X 0 - y 0), sq_abs (X 1 - y 1), sq_abs (y 0 - X 0), sq_abs (y 1 - X 1)]
  have := norm_le_norm_add_norm_sub' vX vy
  rw [n1 X, n1 y]
  linarith [norm_sub_rev vX vy]



/-- **`arrayPot_osc_decay`** (same statement as the lemma of `Potentials.lean`). -/
theorem arrayPot_osc_decay' :
    ∃ C : ℝ, ∀ k ≤ 6, ∀ X : E3, 1 / 2 ≤ rhoAx X →
      ‖iteratedFDeriv ℝ k (fun Y : E3 ↦ arrayPot Y - (2 * Real.log (rhoAx Y / 4) +
        2 * Real.eulerMascheroniConstant)) X‖ ≤ C * Real.exp (-π * rhoAx X) := by
  have hC2 : 0 ≤ 2 * Cpois / π := by
    have : 0 ≤ Cpois := by
      unfold Cpois
      have : 0 ≤ ∑' n : ℤ, |(n : ℝ)| * Real.exp (-(π / 4) * |(n : ℝ)|) :=
        tsum_nonneg fun n => by positivity
      positivity
    positivity
  refine ⟨∑ k ∈ Finset.range 7, (2 ^ (3 + 1) * 3 * (k : ℝ) / (1 / 4)) ^ k *
    ((2 * Cpois / π) * Real.exp (π / 4)), ?_⟩
  intro k hk X hX
  have hball : ∀ y ∈ ball X (1 / 4 : ℝ), 1 / 4 ≤ rhoAx y ∧ rhoAx X - 1 / 4 ≤ rhoAx y := by
    intro y hy
    have h1 := mem_ball_iff_norm.1 hy
    have h2 := rhoAx_ge X y
    constructor <;> linarith
  have hharm : HarmonicOnNhd Uf (ball X (1 / 4 : ℝ)) := fun y hy =>
    harmonicAt_Uf y (by linarith [(hball y hy).1])
  have hb := hharm.norm_iteratedFDeriv_le_of_norm_le
    (M := (2 * Cpois / π) * Real.exp (π / 4) * Real.exp (-π * rhoAx X))
    (fun y hy => ?_) (by norm_num : (0 : ℝ) < 1 / 4) k
  · rw [finrank_euclideanSpace_fin] at hb
    show ‖iteratedFDeriv ℝ k Uf X‖ ≤ _
    refine hb.trans ?_
    have hnn : ∀ i ∈ Finset.range 7, 0 ≤ (2 ^ (3 + 1) * 3 * (i : ℝ) / (1 / 4)) ^ i *
        ((2 * Cpois / π) * Real.exp (π / 4)) := fun i _ => by positivity
    have hle := Finset.single_le_sum hnn (Finset.mem_range.2 (show k < 7 by omega))
    have hE : 0 ≤ Real.exp (-π * rhoAx X) := (Real.exp_pos _).le
    calc (2 ^ (3 + 1) * 3 * (k : ℝ) / (1 / 4)) ^ k *
          ((2 * Cpois / π) * Real.exp (π / 4) * Real.exp (-π * rhoAx X))
        = ((2 ^ (3 + 1) * 3 * (k : ℝ) / (1 / 4)) ^ k * ((2 * Cpois / π) * Real.exp (π / 4))) *
          Real.exp (-π * rhoAx X) := by push_cast; ring
      _ ≤ _ := by
          push_cast at hle ⊢
          exact mul_le_mul_of_nonneg_right hle hE
  · rw [Real.norm_eq_abs]
    obtain ⟨h1, h2⟩ := hball y hy
    refine (abs_Uf_le y h1).trans ?_
    have : Real.exp (-(π * rhoAx y)) ≤ Real.exp (π / 4) * Real.exp (-π * rhoAx X) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith [Real.pi_pos]
    calc 2 * Cpois / π * Real.exp (-(π * rhoAx y))
        ≤ 2 * Cpois / π * (Real.exp (π / 4) * Real.exp (-π * rhoAx X)) :=
          mul_le_mul_of_nonneg_left this hC2
      _ = _ := by ring

end EinsteinSmallDiameter.Assembly.PotentialDecay

namespace EinsteinSmallDiameter
namespace Assembly
namespace Potentials

open Real in
/-- **Exponential decay of the oscillating part of the array potential**:
for `ρ ≥ 1/2` the function
`arrayPot − (2 log(ρ/4) + 2γ_E)` and its derivatives up to order 6 are bounded by `C e^{−πρ}`.
Proved as `PotentialDecay.arrayPot_osc_decay'` (Poisson summation and a Bessel `K₁` bound). -/
theorem arrayPot_osc_decay :
    ∃ C : ℝ, ∀ k ≤ 6, ∀ X : E3, 1 / 2 ≤ rhoAx X →
      ‖iteratedFDeriv ℝ k (fun Y : E3 ↦ arrayPot Y - (2 * Real.log (rhoAx Y / 4) +
        2 * Real.eulerMascheroniConstant)) X‖ ≤ C * Real.exp (-π * rhoAx X) :=
  PotentialDecay.arrayPot_osc_decay'

end Potentials
end Assembly
end EinsteinSmallDiameter
