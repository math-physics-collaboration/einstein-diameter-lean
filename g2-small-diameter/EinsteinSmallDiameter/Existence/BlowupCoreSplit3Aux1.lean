import EinsteinSmallDiameter.Existence.BlowupCoreSplit2
import EinsteinSmallDiameter.Existence.CoreStep1Aux

/-!
# Helpers of `BlowupCoreSplit3.lean` (1): the model form `phiNκ`

`phiNκ κ p = pullAlt (id × κ) (phiN p)` (for `κ ≠ 0`), whence positivity and positivity of readings;
affine dependence on `κ²`; smoothness.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set

namespace EinsteinSmallDiameter
namespace Existence
open Models Construction ContinuousAlternatingMap
local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- `phiNκ κ p = dx¹²³ + κ² ∑ dxⁱ ∧ Wᵢ` as one sum of `Alt 3`. -/
theorem bcs3a_key (Y : CoreY) (κ : ℝ) (p : E3 × Y.ah.Y) :
    phiNκ Y κ p = (wedge (wedge (atPoint (dxN Y 0) p) (atPoint (dxN Y 1) p))
      (atPoint (dxN Y 2) p) : Alt 3) + (κ ^ 2) •
      (∑ i, (wedge (atPoint (dxN Y i) p) (atPoint (WN Y i) p) : Alt 3)) := by
  show (wedge (wedge (atPoint (dxN Y 0) p) (atPoint (dxN Y 1) p))
      (atPoint (dxN Y 2) p) : Alt 3) + ∑ i, (κ ^ 2) • (wedge (atPoint (dxN Y i) p) (atPoint (WN Y i) p) : Alt 3) = _
  rw [Finset.smul_sum]

/-- `phiNκ κ` is affine in `κ²`. -/
theorem bcs3a_eq (Y : CoreY) (κ : ℝ) (p : E3 × Y.ah.Y) :
    phiNκ Y κ p = phiNκ Y 0 p + (κ ^ 2) • (phiNκ Y 1 p - phiNκ Y 0 p) := by
  obtain ⟨T, S, h⟩ : ∃ T S : Alt 3, ∀ κ : ℝ, phiNκ Y κ p = T + (κ ^ 2) • S :=
    ⟨_, _, fun κ => bcs3a_key Y κ p⟩
  have key : (T + (κ ^ 2) • S : Alt 3) = (T + (0 : ℝ) ^ 2 • S : Alt 3) +
      (κ ^ 2) • ((T + (1 : ℝ) ^ 2 • S : Alt 3) - (T + (0 : ℝ) ^ 2 • S : Alt 3)) := by module
  rw [h κ, h 0, h 1]
  exact key

/-- `phiNκ κ` is a smooth form. -/
theorem bcs3a_smooth (Y : CoreY) (κ : ℝ) : TauCeti.IsSmoothForm 𝓘₇ ∞ (phiNκ Y κ) := by
  have : phiNκ Y κ = ((TauCeti.RoughForm.wedge (TauCeti.RoughForm.wedge (dxN Y 0) (dxN Y 1)) (dxN Y 2) :
        TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3) +
      ∑ i, (κ ^ 2) • (TauCeti.RoughForm.wedge (dxN Y i) (WN Y i) : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3)) := by
    funext p
    simp only [phiNκ, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
    rfl
  rw [this]
  refine TauCeti.IsSmoothForm.add (((CoreStep1Aux.dxN_smooth Y 0).wedge (CoreStep1Aux.dxN_smooth Y 1)).wedge (CoreStep1Aux.dxN_smooth Y 2)) ?_
  exact TauCeti.IsSmoothForm.sum _ _ fun i _ => ((CoreStep1Aux.dxN_smooth Y i).wedge (CoreStep1Aux.WN_smooth Y i)).smul _

/-- the automorphism `id × κ` of `E7`. -/
noncomputable def bcs3a_A (κ : ℝ) (hκ : κ ≠ 0) : E7 ≃L[ℝ] E7 :=
  ContinuousLinearEquiv.equivOfInverse
    ((e37 : (E3 × E4) →L[ℝ] E7).comp
      ((ContinuousLinearMap.fst ℝ E3 E4).prod (κ • ContinuousLinearMap.snd ℝ E3 E4) |>.comp
        (e37.symm : E7 →L[ℝ] (E3 × E4))))
    ((e37 : (E3 × E4) →L[ℝ] E7).comp
      ((ContinuousLinearMap.fst ℝ E3 E4).prod (κ⁻¹ • ContinuousLinearMap.snd ℝ E3 E4) |>.comp
        (e37.symm : E7 →L[ℝ] (E3 × E4))))
    (fun u => by simp [hκ]) (fun u => by simp [hκ])

/-- Formula for `bcs3a_A`. -/
theorem bcs3a_A_apply (κ : ℝ) (hκ : κ ≠ 0) (u : E7) :
    bcs3a_A κ hκ u = e37 ((e37.symm u).1, κ • (e37.symm u).2) := by
  simp [bcs3a_A]

/-- `dxⁱ` is invariant under the automorphism `id × κ`. -/
theorem bcs3a_dx_A (Y : CoreY) (κ : ℝ) (hκ : κ ≠ 0) (p : E3 × Y.ah.Y) (i : Fin 3) :
    (atPoint (dxN Y i) p).compContinuousLinearMap (bcs3a_A κ hκ : E7 →L[ℝ] E7) = atPoint (dxN Y i) p := by
  ext v
  have hv : v = ![v 0] := by funext j; fin_cases j; rfl
  have h1 : ((atPoint (dxN Y i) p).compContinuousLinearMap (bcs3a_A κ hκ : E7 →L[ℝ] E7)) v
      = atPoint (dxN Y i) p ![bcs3a_A κ hκ (v 0)] := by
    show atPoint (dxN Y i) p (fun j => bcs3a_A κ hκ (v j)) = _
    congr 1; funext j; fin_cases j; rfl
  rw [h1, dxN_apply, bcs3a_A_apply]
  conv_rhs => rw [hv, dxN_apply]
  simp

/-- `Wᵢ` is multiplied by `κ²` under the automorphism `id × κ`. -/
theorem bcs3a_W_A (Y : CoreY) (κ : ℝ) (hκ : κ ≠ 0) (p : E3 × Y.ah.Y) (i : Fin 3) :
    (atPoint (WN Y i) p).compContinuousLinearMap (bcs3a_A κ hκ : E7 →L[ℝ] E7) =
      (κ ^ 2) • atPoint (WN Y i) p := by
  ext v
  have hv : v = ![v 0, v 1] := by funext j; fin_cases j <;> rfl
  have h1 : ((atPoint (WN Y i) p).compContinuousLinearMap (bcs3a_A κ hκ : E7 →L[ℝ] E7)) v
      = atPoint (WN Y i) p ![bcs3a_A κ hκ (v 0), bcs3a_A κ hκ (v 1)] := by
    show atPoint (WN Y i) p (fun j => bcs3a_A κ hκ (v j)) = _
    congr 1; funext j; fin_cases j <;> rfl
  rw [h1, WN_apply]
  show _ = κ ^ 2 • atPoint (WN Y i) p v
  conv_rhs => rw [hv, WN_apply]
  simp only [bcs3a_A_apply, ContinuousLinearEquiv.symm_apply_apply]
  have := ContinuousAlternatingMap.map_smul_univ ((Y.ah.W i).val p.2) (fun _ : Fin 2 => κ)
    ![(e37.symm (v 0)).2, (e37.symm (v 1)).2]
  refine Eq.trans ?_ (this.trans ?_)
  · congr 1; funext j; fin_cases j <;> rfl
  · simp [pow_two]

/-- `phiNκ κ p = (id × κ)^* (phiN p)` for `κ ≠ 0`. -/
theorem bcs3a_pull (Y : CoreY) (κ : ℝ) (hκ : κ ≠ 0) (p : E3 × Y.ah.Y) :
    phiNκ Y κ p = pullAlt (bcs3a_A κ hκ : E7 →L[ℝ] E7) (phiN Y p) := by
  set D : E7 →L[ℝ] E7 := (bcs3a_A κ hκ : E7 →L[ℝ] E7) with hD
  have hadd : ∀ (a b : Alt 3), (a + b).compContinuousLinearMap D =
      a.compContinuousLinearMap D + b.compContinuousLinearMap D :=
    fun a b => map_add (ContinuousAlternatingMap.compContinuousLinearMapₗ D) a b
  have hsum : ∀ (f : Fin 3 → Alt 3), (∑ i, f i).compContinuousLinearMap D =
      ∑ i, (f i).compContinuousLinearMap D :=
    fun f => map_sum (ContinuousAlternatingMap.compContinuousLinearMapₗ D) f _
  have Pg : ∀ {k l : ℕ} (a : E7 [⋀^Fin k]→L[ℝ] ℝ) (b : E7 [⋀^Fin l]→L[ℝ] ℝ),
      (wedge a b).compContinuousLinearMap D =
        wedge (a.compContinuousLinearMap D) (b.compContinuousLinearMap D) :=
    fun a b => (wedge_compContinuousLinearMap D a b).symm
  have hsmul : ∀ (c : ℝ) (a : Alt 3), (c • a).compContinuousLinearMap D =
      c • a.compContinuousLinearMap D :=
    fun c a => map_smul (ContinuousAlternatingMap.compContinuousLinearMapₗ D) c a
  have hphiN : (phiN Y p : Alt 3) = (wedge (wedge (atPoint (dxN Y 0) p) (atPoint (dxN Y 1) p))
      (atPoint (dxN Y 2) p) : Alt 3) + ∑ i, (wedge (atPoint (dxN Y i) p) (atPoint (WN Y i) p) : Alt 3) := rfl
  have key : (phiNκ Y κ p : Alt 3) = (phiN Y p : Alt 3).compContinuousLinearMap D := by
    rw [bcs3a_key, hphiN]
    erw [hadd, hsum]
    rw [Pg, Pg]
    rw [bcs3a_dx_A Y κ hκ p 0, bcs3a_dx_A Y κ hκ p 1, bcs3a_dx_A Y κ hκ p 2]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pg, bcs3a_dx_A Y κ hκ p i, bcs3a_W_A Y κ hκ p i, wedge_smul_right]
  exact key

/-- `phiNκ κ` is positive for `κ ≠ 0`. -/
theorem bcs3a_positive (Y : CoreY) {κ : ℝ} (hκ : κ ≠ 0) (p : E3 × Y.ah.Y) :
    IsPositive (phiNκ Y κ p) := by
  rw [bcs3a_pull Y κ hκ p]
  exact isPositive_pullAlt (phiN_positive Y p) _

/-- The reading of `phiNκ κ` (`κ ≠ 0`) in a map with invertible differential is positive. -/
theorem bcs3a_reading_pos (Y : CoreY) {κ : ℝ} (hκ : κ ≠ 0) {c : E7 → E3 × Y.ah.Y} {p : E7}
    (hc : (mfderiv 𝓘₇ 𝓘₇ c p).IsInvertible) : IsPositive (chartReading c (phiNκ Y κ) p) := by
  obtain ⟨e, he⟩ := hc
  let e' : E7 ≃L[ℝ] E7 := e
  have : chartReading c (phiNκ Y κ) p = pullAlt (e' : E7 →L[ℝ] E7) (phiNκ Y κ (c p)) := by
    rw [show (e' : E7 →L[ℝ] E7) = mfderiv 𝓘₇ 𝓘₇ c p from he]; rfl
  rw [this]
  exact isPositive_pullAlt (bcs3a_positive Y hκ (c p)) e'
