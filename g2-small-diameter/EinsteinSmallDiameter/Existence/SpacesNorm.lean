import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Algebra.Module.Submodule.Basic

/-!
# Normed spaces cut out by an `ℝ≥0∞`-valued norm (generic part)

The Banach spaces of the existence proof are all of the same shape: a linear subspace `S`
of some space of forms on which an `ℝ≥0∞`-valued weighted Hölder norm `N` is finite, with norm
`‖x‖ = (N x).toReal`. This file turns such data into a `NormedAddCommGroup` and `NormedSpace`
(on the type synonym `ESub S N`), and gives the completeness criterion used for every space:
a sequence of `S` that is Cauchy for `N` has a limit in `S` in the sense of `N`.

Everything here is proved.
-/

open Filter Topology
open scoped ENNReal NNReal

namespace EinsteinSmallDiameter
namespace Existence

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `N` is a norm on the submodule `S`, with finite values there: subadditive, absolutely
homogeneous, definite. (The weighted norms on the spaces `X, 𝔙, Y, W`.) -/
structure ENormOn (S : Submodule ℝ E) (N : E → ℝ≥0∞) : Prop where
  fin : ∀ x ∈ S, N x ≠ ⊤
  add_le : ∀ x ∈ S, ∀ y ∈ S, N (x + y) ≤ N x + N y
  smul : ∀ (c : ℝ), ∀ x ∈ S, N (c • x) = ENNReal.ofReal |c| * N x
  eq_zero : ∀ x ∈ S, N x = 0 → x = 0

/-- The subspace `S`, as the type carrying the norm `N` (a type synonym of `↥S`). -/
def ESub (S : Submodule ℝ E) (_N : E → ℝ≥0∞) : Type _ := S

namespace ESub

variable (S : Submodule ℝ E) (N : E → ℝ≥0∞)

instance : AddCommGroup (ESub S N) := inferInstanceAs (AddCommGroup S)
instance : Module ℝ (ESub S N) := inferInstanceAs (Module ℝ S)

/-- The inclusion into `E`, as a linear map. -/
def val : ESub S N →ₗ[ℝ] E := S.subtype

theorem val_mem (x : ESub S N) : val S N x ∈ S := (x : S).2

/-- An element from a member of `S`. -/
def mk (x : E) (hx : x ∈ S) : ESub S N := (⟨x, hx⟩ : S)

@[simp] theorem val_mk (x : E) (hx : x ∈ S) : val S N (mk S N x hx) = x := rfl

theorem val_injective : Function.Injective (val S N) := Subtype.val_injective

variable {S N}

theorem N_zero (h : ENormOn S N) : N 0 = 0 := by
  have := h.smul 0 0 S.zero_mem
  simpa using this

/-- The group norm `x ↦ (N x).toReal`. -/
noncomputable def addGroupNorm (h : ENormOn S N) : AddGroupNorm (ESub S N) where
  toFun x := (N (val S N x)).toReal
  map_zero' := by simp only [map_zero, N_zero h, ENNReal.toReal_zero]
  add_le' x y := by
    have hx := h.fin _ (val_mem S N x)
    have hy := h.fin _ (val_mem S N y)
    rw [map_add, ← ENNReal.toReal_add hx hy]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hx, hy⟩)
      (h.add_le _ (val_mem S N x) _ (val_mem S N y))
  neg' x := by
    have := h.smul (-1) _ (val_mem S N x)
    simp only [neg_smul, one_smul, abs_neg, abs_one, ENNReal.ofReal_one, one_mul] at this
    simp only [map_neg, this]
  eq_zero_of_map_eq_zero' x hx := by
    have hfin := h.fin _ (val_mem S N x)
    have h0 : N (val S N x) = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff _).1 hx with h' | h'
      · exact h'
      · exact absurd h' hfin
    exact val_injective S N (by rw [h.eq_zero _ (val_mem S N x) h0, map_zero])

end ESub

/-- `ENormOn` as a class argument (so that the instances below fire). -/
abbrev ENormFact (S : Submodule ℝ E) (N : E → ℝ≥0∞) : Prop := Fact (ENormOn S N)

namespace ESub

variable {S : Submodule ℝ E} {N : E → ℝ≥0∞}

noncomputable instance instNormedAddCommGroup [h : Fact (ENormOn S N)] :
    NormedAddCommGroup (ESub S N) :=
  (addGroupNorm h.out).toNormedAddCommGroup

theorem norm_def [h : Fact (ENormOn S N)] (x : ESub S N) : ‖x‖ = (N (val S N x)).toReal := rfl

theorem N_ne_top [h : Fact (ENormOn S N)] (x : ESub S N) : N (val S N x) ≠ ⊤ :=
  h.out.fin _ (val_mem S N x)

noncomputable instance instNormedSpace [h : Fact (ENormOn S N)] : NormedSpace ℝ (ESub S N) where
  norm_smul_le c x := by
    rw [norm_def, norm_def, map_smul, h.out.smul c _ (val_mem S N x), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg c), Real.norm_eq_abs]

theorem dist_eq [Fact (ENormOn S N)] (x y : ESub S N) :
    dist x y = (N (val S N x - val S N y)).toReal := by
  rw [dist_eq_norm, norm_def, map_sub]

/-- **Completeness criterion.** If every sequence of `S` that is Cauchy for `N` has an `N`-limit
in `S`, then `ESub S N` is a Banach space. -/
theorem completeSpace [h : Fact (ENormOn S N)]
    (hlim : ∀ u : ℕ → E, (∀ n, u n ∈ S) →
      (∀ ε : ℝ≥0∞, 0 < ε → ∃ n₀, ∀ m ≥ n₀, ∀ n ≥ n₀, N (u m - u n) ≤ ε) →
      ∃ l ∈ S, Tendsto (fun n => N (l - u n)) atTop (𝓝 0)) :
    CompleteSpace (ESub S N) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨l, hlS, hl⟩ := hlim (fun n => val S N (u n)) (fun n => val_mem S N (u n)) (by
    intro ε hε
    rw [Metric.cauchySeq_iff] at hu
    by_cases htop : ε = ⊤
    · exact ⟨0, fun m _ n _ => by simp [htop]⟩
    have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
    obtain ⟨n₀, hn₀⟩ := hu ε.toReal hεr
    refine ⟨n₀, fun m hm n hn => ?_⟩
    have hd := hn₀ m hm n hn
    rw [dist_eq, ← map_sub] at hd
    have hfin := h.out.fin _ (val_mem S N (u m - u n))
    rw [← map_sub]
    exact (ENNReal.toReal_le_toReal hfin htop).1 hd.le)
  refine ⟨mk S N l hlS, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have : (fun n => dist (u n) (mk S N l hlS)) = fun n => (N (l - val S N (u n))).toReal := by
    funext n
    rw [dist_comm, dist_eq, val_mk]
  rw [this]
  have h0 : (0 : ℝ) = (0 : ℝ≥0∞).toReal := rfl
  rw [h0]
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hl

end ESub

end Existence
end EinsteinSmallDiameter
