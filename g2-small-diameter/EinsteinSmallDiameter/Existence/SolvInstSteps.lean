import EinsteinSmallDiameter.Existence.SolvInstSpaces
import EinsteinSmallDiameter.Existence.SolvInstCore
import EinsteinSmallDiameter.Existence.SolvInstStepsAux1

/-!
# Layer 5: the steps on the concrete spaces, and the assembly

For `O : SolvOps D` and the spaces of `SolvInstSpaces.lean`:
* `exists_Pc` / `exists_PTc` / `exists_muc`: `P` and `μ` as maps into `𝒴`
  (`(Pη, d(Pη))`, `(μv, 0)`), from `d4_P`, `d4_mu`;
* `exists_beta_R`: `β = (τ₀𝔻⁽¹⁾)⁻¹∘B`, `𝖱`, and the Step 1 estimates, for a
  universal smallness constant;
* `exists_step3`: the compressed operator `A` on `E = 𝒮² ∩ {dη ∈ L²}`, with
  compact-remainder estimate, maximality and the regularity transfer;
* `exists_transfer`: `Π_𝖳 : XS ≃ XTS` and the compact difference;
* `smooth_sol_conc`: regularity bootstrap for solutions with smooth right side;
* `links_conc`: the representation facts.
* `exists_solvInstData_of_steps` assembles a `SolvInstData D` from these.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set

set_option warn.classDefReducibility false

/- The spaces of `SolvInstSpaces.lean` are submodules of products of Bessel-potential spaces;
synthesising their instances needs more than the default type-class budget. -/
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

variable {D : G2Datum} (O : SolvOps D)

/-- **Lemma.** `P` on the slice `𝔤*η = 0`, as a map into `𝒴`: `η ↦ (Pη, d(Pη))`
(`d4_P`; `ContinuousLinearMap.codRestrict` of `WithLp.toLp` of `(P, dP)`). -/
theorem exists_Pc : ∃ Pc : XH O →L[ℝ] YH O, ∀ x,
    ((YH.val O (Pc x)).fst = O.P (XH.val O x)) ∧ (YH.val O (Pc x)).snd = O.dP (XH.val O x) := by
  exact exists_Pc_aux O

/-- **Lemma.** The same on the Route A slice. -/
theorem exists_PTc : ∃ PTc : XTH O →L[ℝ] YH O, ∀ x,
    ((YH.val O (PTc x)).fst = O.P (XTH.val O x)) ∧ (YH.val O (PTc x)).snd = O.dP (XTH.val O x) := by
  exact exists_PTc_aux O

/-- **Lemma.** `μ` as a map into `𝒴`: `v ↦ (μv, 0)` (`d4_mu`). -/
theorem exists_muc : ∃ muc : VH O →L[ℝ] YH O, ∀ v,
    ((YH.val O (muc v)).fst = O.mu (VH.val O v)) ∧ (YH.val O (muc v)).snd = 0 := by
  exact exists_muc_aux O

/-- `P` on the slice `𝔤*η = 0` into `𝒴`. -/
noncomputable def Pc : XH O →L[ℝ] YH O := (exists_Pc O).choose
/-- `P` on the Route A slice into `𝒴`. -/
noncomputable def PTc : XTH O →L[ℝ] YH O := (exists_PTc O).choose
/-- `μ` into `𝒴`. -/
noncomputable def muc : VH O →L[ℝ] YH O := (exists_muc O).choose

/-- **Characterisation of `β`** (so that statements about it are about `β = (τ₀𝔻⁽¹⁾)⁻¹ ∘ B_φ`):
`τ₀⁻¹B_φ(f, df)/vol = 𝔻⁽¹⁾(β f)` (first component of `(𝔻⁽¹⁾, d*)`). -/
def BetaChar (β : YH O →L[ℝ] VH O) : Prop :=
  ∀ y : YH O, (O.dirac 1 (VH.val O (β y))).1 =
    O.B ((YH.val O y).fst, (YH.val O y).snd)

/-- **Characterisation of `𝖱`**: `𝖱η` is an exact gauge direction, `𝖱η = ⋆𝔤W` for some
`W ∈ H²(TM)` (first component; the second is then `d⋆𝔤W`). Together with `β ∘ (P - 𝖱) = 0` this
determines `𝖱` (`B(⋆𝔤W) = 𝔤*𝔤W`, so `β(⋆𝔤W) = 0` forces `𝔤W = 0`). -/
def RChar (R : XH O →L[ℝ] YH O) : Prop :=
  ∀ x, ∃ W : HVF D.toSevenManifold 2,
    (YH.val O (R x)).fst = (formSCP D.toSevenManifold 4).inclusion (by norm_num)
      (O.star31 (O.gmap2 W))

/-! The step statements `exists_beta_R`, `exists_step3`, `exists_transfer`, `smooth_sol_conc`
are proved in the split forms of
`SolvInstStepsSplit*.lean`: `exists_beta_R'` (also returns injectivity of `𝔻⁽¹⁾` on `𝒱`),
`exists_step3'` (with that injectivity as hypothesis), `exists_transfer'`, `smooth_sol_conc'`. -/

/-- **Lemma. The representation facts** (`smH_injective`, `P_sm`, `mu_sm`, `memY` of smooth
4-forms: `(smH f, smH (df))` lies in `YS` by `d4_sm`; `smH 0 = 0`). -/
theorem links_conc :
    (∀ x v η Vf u, repX O x η → repV O v Vf u →
      repY O (PTc O x - muc O v) (D.P η - D.μ Vf u)) ∧
    (∀ y f f', repY O y f → repY O y f' → f = f') ∧ repY O 0 0 ∧
    (∀ f : TauCeti.RoughForm 𝓘₇ D.M ℝ 4, TauCeti.IsSmoothForm 𝓘₇ ∞ f → ∃ y, repY O y f) ∧
    (∀ x, repX O x 0 → x = 0) ∧ (∀ v, repV O v 0 0 → v = 0) := by
  exact links_aux O (PTc O) (muc O) (fun x => ((exists_PTc O).choose_spec x).1)
    (fun v => ((exists_muc O).choose_spec v).1)

end Existence
end EinsteinSmallDiameter
