import EinsteinSmallDiameter.Existence.SolvInstOpsAux2bNu
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Basic
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree
import TauCeti.Analysis.Normed.Module.Alternating.TopDegree
import TauCeti.Topology.Algebra.Module.Alternating.Curry
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic

open Bundle Set Filter TauCeti
open scoped Manifold ContDiff Topology

/-!
# Wedge pairing helpers (generic part of `exists_theta` of `SolvInstOpsAux2.lean`)

* `castDeg`: change of degree of an alternating form along `n = n'`;
* `stokes_pair`: `∫ dw ∧ β = (-1)^(k+1) ∫ w ∧ dβ` on a compact boundaryless oriented manifold;
* `wpair`, `wpair_nondeg`: the wedge pairing of alternating forms on a finite-dimensional space is
  nondegenerate (proof by induction on the degree with the interior product).
-/

namespace EinsteinSmallDiameter.Existence.SolvOpsAux

section Cast
variable {V : Type*} [AddCommMonoid V] [Module ℝ V] [TopologicalSpace V]

/-- Change of degree of an alternating form along `n = n'` (reindexing the arguments). -/
noncomputable def castDeg {n n' : ℕ} (h : n = n') (γ : V [⋀^Fin n]→L[ℝ] ℝ) : V [⋀^Fin n']→L[ℝ] ℝ :=
  h ▸ γ

theorem castDeg_apply {n n' : ℕ} (h : n = n') (γ : V [⋀^Fin n]→L[ℝ] ℝ) (v : Fin n' → V) :
    castDeg h γ v = γ (v ∘ Fin.cast h) := by
  subst h; rfl

theorem castDeg_add {n n' : ℕ} (h : n = n') (γ γ' : V [⋀^Fin n]→L[ℝ] ℝ) :
    castDeg h (γ + γ') = castDeg h γ + castDeg h γ' := by
  subst h; rfl

theorem castDeg_smul {n n' : ℕ} (h : n = n') (c : ℝ) (γ : V [⋀^Fin n]→L[ℝ] ℝ) :
    castDeg h (c • γ) = c • castDeg h γ := by
  subst h; rfl

end Cast

section Gen
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem isSmoothForm_castDeg {n n' : ℕ} (h : n = n') {φ : RoughForm I M ℝ n}
    (hφ : IsSmoothForm I ∞ φ) :
    IsSmoothForm I ∞ (show RoughForm I M ℝ n' from fun x => castDeg h (φ x)) := by
  subst h; exact hφ


variable [BoundarylessManifold I M] [CompactSpace M] [T2Space M]

/-- **Stokes for a wedge pairing.** For `w` a `k`-form and `β` a `j`-form on a compact boundaryless
oriented manifold of dimension-degree `m = k + j + 1`:
`∫ (dw ∧ β) = (-1)^(k+1) ∫ (w ∧ dβ)` (both read as top forms through `castDeg`). -/
theorem stokes_pair (k j m : ℕ) (hm : k + j + 1 = m) (o : Manifold.Orientation I M (Fin m))
    {w : RoughForm I M ℝ k} {β : RoughForm I M ℝ j} (hw : IsSmoothForm I ∞ w)
    (hβ : IsSmoothForm I ∞ β) :
    integralTopForm o (show RoughForm I M ℝ m from
        fun x => castDeg (by omega : k + 1 + j = m) ((mextDeriv w).wedge β x)) =
      (-1 : ℝ) ^ (k + 1) * integralTopForm o (show RoughForm I M ℝ m from
        fun x => castDeg (by omega : k + (j + 1) = m) (w.wedge (mextDeriv β) x)) := by
  subst hm
  have hφ : IsSmoothForm I ∞ (w.wedge β) := hw.wedge hβ
  have hdw : IsSmoothForm I ∞ (mextDeriv w) := isSmoothForm_mextDeriv hw (by simp)
  have hdβ : IsSmoothForm I ∞ (mextDeriv β) := isSmoothForm_mextDeriv hβ (by simp)
  have hA : IsSmoothForm I ∞ (show RoughForm I M ℝ (k + j + 1) from
      fun x => castDeg (by omega : k + 1 + j = k + j + 1) ((mextDeriv w).wedge β x)) :=
    isSmoothForm_castDeg _ (hdw.wedge hβ)
  have hB : IsSmoothForm I ∞ (show RoughForm I M ℝ (k + j + 1) from
      fun x => castDeg (by omega : k + (j + 1) = k + j + 1) (w.wedge (mextDeriv β) x)) :=
    isSmoothForm_castDeg _ (hw.wedge hdβ)
  have hstokes := integralTopForm_mextDeriv_eq_zero o (hφ.of_le (by simp))
    (isClosed_tsupport _).isCompact
  have hleib : mextDeriv (w.wedge β) = (show RoughForm I M ℝ (k + j + 1) from
      fun x => castDeg (by omega : k + 1 + j = k + j + 1) ((mextDeriv w).wedge β x)) +
      (-1 : ℝ) ^ k • (show RoughForm I M ℝ (k + j + 1) from
      fun x => castDeg (by omega : k + (j + 1) = k + j + 1) (w.wedge (mextDeriv β) x)) := by
    funext x
    ext v
    rw [mextDeriv_wedge (hw.contMDiff.mdifferentiableAt (by simp)) (hβ.contMDiff.mdifferentiableAt (by simp))]
    simp [castDeg_apply]
  rw [hleib, integralTopForm_add_of_compactSpace o (hA.of_le (by simp)) ((hB.smul _).of_le (by simp)),
    integralTopForm_smul] at hstokes
  rw [pow_succ]
  linarith
end Gen
section Nondeg
open ContinuousAlternatingMap Module
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]

/-- The real wedge product of two alternating forms on a vector space (degree `k + l`). -/
noncomputable abbrev wpair {k l : ℕ} (om : V [⋀^Fin k]→L[ℝ] ℝ) (β : V [⋀^Fin l]→L[ℝ] ℝ) :
    V [⋀^Fin (k + l)]→L[ℝ] ℝ :=
  pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ om β

/-- A nonzero form `β` of degree `l` has a wedge partner `om` of the complementary degree `k`
with `om ∧ β ≠ 0`. -/
theorem wpair_nondeg : ∀ (l k : ℕ), k + l = finrank ℝ V → ∀ β : V [⋀^Fin l]→L[ℝ] ℝ, β ≠ 0 →
    ∃ om : V [⋀^Fin k]→L[ℝ] ℝ, wpair om β ≠ 0 := by
  intro l
  induction l with
  | zero =>
    intro k hk β hβ
    have hk' : finrank ℝ V = k := by omega
    let b : Module.Basis (Fin k) ℝ V := Module.finBasisOfFinrankEq ℝ V hk'
    refine ⟨b.continuousDet, ?_⟩
    intro h
    have h0 : β 0 ≠ 0 := by
      intro h0
      apply hβ
      ext v
      have : v = 0 := Subsingleton.elim _ _
      subst this; simpa using h0
    have := congrArg (fun f => f b) h
    rw [pairedWedge_apply_zero_right] at this
    simp at this
    rcases this with h1 | h1
    · have h2 := b.det_self
      rw [h1] at h2
      simp at h2
    · exact h0 (by rwa [show (0 : Fin 0 → V) = ![] from Subsingleton.elim _ _])
  | succ l ih =>
    intro k hk β hβ
    have hr : ∃ r, curryLeftTopological β r ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      apply hβ
      ext v
      have h1 := congrArg (fun f => f (Fin.tail v)) (hcon (v 0))
      simp only [curryLeftTopological_apply_apply] at h1
      rw [show (Matrix.vecCons (v 0) (Fin.tail v) : Fin (l + 1) → V) = v from Fin.cons_self_tail v] at h1
      simpa using h1
    obtain ⟨r, hr⟩ := hr
    obtain ⟨om', hom'⟩ := ih (k + 1) (by omega) _ hr
    refine ⟨curryLeftTopological om' r, ?_⟩
    intro h
    apply hom'
    have hzero : wpair om' β = 0 :=
      ContinuousAlternatingMap.eq_zero_of_finrank_lt _ (by simp; omega)
    ext w
    have key := curryLeftTopological_pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂ om' β r w
    have hz : (curryLeftTopological (n := k + 1 + l) (wpair (k := k + 1) (l := l + 1) om' β) r) w = 0 := by
      rw [hzero]; simp
    rw [hz] at key
    have h3 : (wpair (k := k) (l := l + 1) (curryLeftTopological om' r) β) (w ∘ Fin.cast (show k + (l + 1) = k + 1 + l by omega)) = 0 := by
      rw [h]; rfl
    have key' : (-1 : ℝ) ^ (k + 1) • (wpair om' (curryLeftTopological β r)) w = 0 := by
      have := key
      unfold wpair at h3 ⊢
      rw [h3, zero_add] at this
      exact this.symm
    have hne : ((-1 : ℝ) ^ (k + 1)) ≠ 0 := by simp
    simpa [hne] using key'
end Nondeg
end EinsteinSmallDiameter.Existence.SolvOpsAux
