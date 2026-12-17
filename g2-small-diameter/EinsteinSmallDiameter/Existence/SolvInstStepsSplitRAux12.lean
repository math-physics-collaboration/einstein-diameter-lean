import EinsteinSmallDiameter.Existence.SolvInstStepsSplitRAux8

/-!
# Helpers 12: `B((P - 𝖱)η) = 0` from the weak equation of `W_η`

`grpD_BPR` is the content of the lemma `B_P_sub_R` of `SolvInstStepsSplitR.lean`, stated for abstract
`y = a - b ∈ 𝒴` so that it does not mention `Pc`, `Rop`.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set MeasureTheory

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

variable {D : G2Datum}

/-- `B(y) = 0` for `y = a - b ∈ 𝒴` with `a = (Pη, dPη)` and `b = (⋆𝔤V, d⋆𝔤V)`, where
`V ∈ H²` solves the weak equation `𝔤*𝔤V = 𝔞(η)♯`. -/
theorem grpD_BPR (O : SolvOps D) (S : L2F D 4 →L[ℝ] L2F D 3)
    (hS : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 4, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      S (smL D 4 w) = smL D 3 (fun x => starφ (D.φ x) Models.four_add_three (w x)))
    (d41 : HF D.toSevenManifold 4 1 →L[ℝ] HF D.toSevenManifold 5 0)
    (hd : ∀ f, O.d4 ((formSCP D.toSevenManifold 4).inclusion (by norm_num) f) = incl5 (d41 f))
    (y a b : YH O) (hy : y = a - b) (η : HF D.toSevenManifold 3 1) (V : HVF D.toSevenManifold 2)
    (f : HF D.toSevenManifold 4 1) (hf : f = O.star31 (O.gmap2 V))
    (haf : (YH.val O a).fst = O.P η) (has : (YH.val O a).snd = O.dP η)
    (hbf : (YH.val O b).fst = (formSCP D.toSevenManifold 4).inclusion (by norm_num) f)
    (hbs : (YH.val O b).snd = d41 f)
    (hweak : ∀ Z : (x : D.M) → TangentSpace 𝓘₇ x, SmoothVF D.toSevenManifold Z →
      ⟪toL2 D 3 (O.gmap ((vecSCP D.toSevenManifold).inclusion (by norm_num) V)),
        smL D 3 (D.gaugeMap Z)⟫ = ⟪toL2 D 1 (O.a η), smL D 1 (flatφ D.φ Z)⟫) :
    O.B ((YH.val O y).fst, (YH.val O y).snd) = 0 := by
  have hv : YH.val O y = YH.val O a - YH.val O b := by rw [hy]; rfl
  have h1 : (YH.val O y).fst = O.P η - (formSCP D.toSevenManifold 4).inclusion (by norm_num) f := by
    rw [hv]; simp only [WithLp.sub_fst]; rw [haf, hbf]
  have h2 : (YH.val O y).snd = O.dP η - d41 f := by
    rw [hv]; simp only [WithLp.sub_snd]; rw [has, hbs]
  rw [h1, h2]
  exact grpD_B_sub O S hS d41 hd η V f hf hweak

end Existence
end EinsteinSmallDiameter
