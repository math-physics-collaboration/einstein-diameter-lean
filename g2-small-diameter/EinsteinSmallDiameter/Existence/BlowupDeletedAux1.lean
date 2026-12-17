import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Trace
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Helpers for `BlowupDeletedSteps.lean`: compactness of single affine subspaces

General finite-dimensional real inner product space `E`. An affine subspace `P` is `o + K` with
`o ⟂ K`; `infDist p P = ‖(1 - π_K) p - o‖`; sequences of such pairs have convergent subsequences
(Bolzano-Weierstrass for `(π_K, o)`), the limit is again an orthogonal projection and a vector
orthogonal to its range, and the dimension (trace) cannot go up.
-/

open scoped Topology
open Metric Filter Set

namespace EinsteinSmallDiameter
namespace Existence

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- distance to the affine subspace `o + K`, `o ⟂ K`. -/
theorem dA_infDist_mk' (K : Submodule ℝ E) (o : E) (ho : o ∈ Kᗮ) (p : E) :
    infDist p ((AffineSubspace.mk' o K : AffineSubspace ℝ E) : Set E) =
      ‖(1 - K.starProjection) p - o‖ := by
  have hπo : K.starProjection o = 0 := (Submodule.starProjection_apply_eq_zero_iff K).2 ho
  have hmem : ∀ q, q ∈ ((AffineSubspace.mk' o K : AffineSubspace ℝ E) : Set E) ↔ q - o ∈ K := by
    intro q; exact AffineSubspace.mem_mk'
  apply le_antisymm
  · have hq : K.starProjection p + o ∈ ((AffineSubspace.mk' o K : AffineSubspace ℝ E) : Set E) := by
      rw [hmem]; simp
    refine (infDist_le_dist_of_mem hq).trans (le_of_eq ?_)
    rw [dist_eq_norm]; congr 1
    simp [sub_sub]
  · refine (le_infDist ⟨o, AffineSubspace.self_mem_mk' o K⟩).2 (fun q hq => ?_)
    rw [hmem] at hq
    have hπq : K.starProjection (q - o) = q - o := K.starProjection_eq_self_iff.2 hq
    have hq' : K.starProjection q = q - o := by
      rw [map_sub, hπo, sub_zero] at hπq; exact hπq
    have h1 : (1 - K.starProjection) p - o = Kᗮ.starProjection (p - q) := by
      rw [Submodule.starProjection_orthogonal']
      simp [hq']
      abel
    rw [h1, dist_eq_norm]
    exact Kᗮ.norm_starProjection_apply_le _

/-- application of convergent operators to convergent vectors. -/
theorem dA_tendsto_apply {ι : Type*} {l : Filter ι} {f : ι → E →L[ℝ] E} {f0 : E →L[ℝ] E}
    {g : ι → E} {g0 : E} (hf : Tendsto f l (𝓝 f0)) (hg : Tendsto g l (𝓝 g0)) :
    Tendsto (fun n => f n (g n)) l (𝓝 (f0 g0)) :=
  (isBoundedBilinearMap_apply.continuous.tendsto (f0, g0)).comp (hf.prodMk_nhds hg)

/-- trace of an orthogonal projection is the dimension. -/
theorem dA_trace_starProjection (K : Submodule ℝ E) :
    LinearMap.trace ℝ E K.starProjection.toLinearMap = (Module.finrank ℝ K : ℝ) := by
  have h : LinearMap.IsProj K K.starProjection.toLinearMap :=
    ⟨fun x => K.starProjection_apply_mem x, fun x hx => K.starProjection_eq_self_iff.2 hx⟩
  exact h.trace

/-- parametrisation of a nonempty affine subspace. -/
theorem dA_param (P : AffineSubspace ℝ E) (hP : (P : Set E).Nonempty) :
    ∃ o ∈ (P.direction)ᗮ, P = AffineSubspace.mk' o P.direction := by
  obtain ⟨p0, hp0⟩ := hP
  set V := P.direction
  have h1 : p0 - V.starProjection p0 ∈ Vᗮ := Submodule.sub_starProjection_mem_orthogonal p0
  have h2 : p0 - V.starProjection p0 ∈ P := by
    have : (-(V.starProjection p0)) +ᵥ p0 ∈ P :=
      AffineSubspace.vadd_mem_of_mem_direction (neg_mem (V.starProjection_apply_mem p0)) hp0
    simpa [sub_eq_add_neg, add_comm] using this
  exact ⟨_, h1, (AffineSubspace.mk'_eq h2).symm⟩


/-- compactness of single affine subspaces (general finite-dimensional version). -/
theorem dA_affine_subseq (d : ℕ) (P : ℕ → AffineSubspace ℝ E) (r : ℝ)
    (hne : ∀ n, (P n : Set E).Nonempty) (hdim : ∀ n, Module.finrank ℝ (P n).direction ≤ d)
    (h0 : ∀ n, infDist (0 : E) (P n : Set E) ≤ r) :
    ∃ (φ : ℕ → ℕ) (Q : AffineSubspace ℝ E), StrictMono φ ∧ (Q : Set E).Nonempty ∧
      Module.finrank ℝ Q.direction ≤ d ∧
      TendstoLocallyUniformly (fun n (p : E) => infDist p (P (φ n) : Set E))
        (fun p => infDist p (Q : Set E)) atTop := by
  choose o hoV hPo using fun n => dA_param (P n) (hne n)
  set π : ℕ → (E →L[ℝ] E) := fun n => (P n).direction.starProjection with hπdef
  have hπn : ∀ n, ‖π n‖ ≤ 1 := fun n => (P n).direction.starProjection_norm_le
  have hon : ∀ n, ‖o n‖ ≤ r := by
    intro n
    have := h0 n
    rw [hPo n, dA_infDist_mk' _ _ (hoV n)] at this
    simpa using this
  -- extraction
  obtain ⟨π0, -, φ1, hφ1, hπ1⟩ := tendsto_subseq_of_bounded (isBounded_closedBall (x := (0 : E →L[ℝ] E)) (r := 1))
    (x := π) (fun n => by simpa using hπn n)
  obtain ⟨o0, -, φ2, hφ2, ho2⟩ := tendsto_subseq_of_bounded (isBounded_closedBall (x := (0 : E)) (r := r))
    (x := fun n => o (φ1 n)) (fun n => by simpa using hon (φ1 n))
  have hψ : StrictMono (φ1 ∘ φ2) := hφ1.comp hφ2
  have hπ2 : Tendsto (fun n => π (φ1 (φ2 n))) atTop (𝓝 π0) := hπ1.comp hφ2.tendsto_atTop
  have ho2' : Tendsto (fun n => o (φ1 (φ2 n))) atTop (𝓝 o0) := ho2
  have hidem : IsIdempotentElem π0 := by
    have h := hπ2.mul hπ2
    have h' : (fun n => π (φ1 (φ2 n)) * π (φ1 (φ2 n))) = fun n => π (φ1 (φ2 n)) := by
      funext n; exact (P _).direction.isIdempotentElem_starProjection
    rw [h'] at h
    exact (tendsto_nhds_unique hπ2 h).symm
  have hsym : (π0 : E →ₗ[ℝ] E).IsSymmetric := by
    intro x y
    have h1 : Tendsto (fun n => inner ℝ (π (φ1 (φ2 n)) x) y) atTop (𝓝 (inner ℝ (π0 x) y)) :=
      (dA_tendsto_apply hπ2 tendsto_const_nhds).inner tendsto_const_nhds
    have h2 : Tendsto (fun n => inner ℝ x (π (φ1 (φ2 n)) y)) atTop (𝓝 (inner ℝ x (π0 y))) :=
      tendsto_const_nhds.inner (dA_tendsto_apply hπ2 tendsto_const_nhds)
    have h3 : (fun n => inner ℝ (π (φ1 (φ2 n)) x) y) = fun n => inner ℝ x (π (φ1 (φ2 n)) y) := by
      funext n; exact Submodule.inner_starProjection_left_eq_right _ _ _
    rw [h3] at h1
    exact tendsto_nhds_unique h1 h2
  have hsa : IsSelfAdjoint π0 := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).2 hsym
  obtain ⟨K, hKop, hK0⟩ := isStarProjection_iff_eq_starProjection.1 ⟨hidem, hsa⟩
  have ho0 : o0 ∈ Kᗮ := by
    have h := dA_tendsto_apply hπ2 ho2'
    have h' : (fun n => π (φ1 (φ2 n)) (o (φ1 (φ2 n)))) = fun _ => (0 : E) := by
      funext n
      exact (Submodule.starProjection_apply_eq_zero_iff _).2 (hoV _)
    rw [h'] at h
    have := tendsto_nhds_unique h tendsto_const_nhds
    rw [hK0] at this
    exact (Submodule.starProjection_apply_eq_zero_iff K).1 this
  have hform : ∀ n p, infDist p (P (φ1 (φ2 n)) : Set E) =
      ‖(1 - π (φ1 (φ2 n))) p - o (φ1 (φ2 n))‖ := by
    intro n p
    conv_lhs => rw [hPo (φ1 (φ2 n))]
    exact dA_infDist_mk' _ _ (hoV _) p
  have hQ : ∀ p, infDist p ((AffineSubspace.mk' o0 K : AffineSubspace ℝ E) : Set E) =
      ‖(1 - π0) p - o0‖ := by
    intro p; rw [dA_infDist_mk' K o0 ho0 p, hK0]
  refine ⟨φ1 ∘ φ2, AffineSubspace.mk' o0 K, hψ, AffineSubspace.mk'_nonempty _ _, ?_, ?_⟩
  · -- dimension
    let T : (E →L[ℝ] E) →ₗ[ℝ] ℝ := (LinearMap.trace ℝ E) ∘ₗ (ContinuousLinearMap.coeLM ℝ)
    have hT : Continuous T := LinearMap.continuous_of_finiteDimensional T
    have hTn : ∀ n, T (π n) = (Module.finrank ℝ (P n).direction : ℝ) := fun n =>
      dA_trace_starProjection _
    have hlim : Tendsto (fun n => T (π (φ1 (φ2 n)))) atTop (𝓝 (T π0)) :=
      (hT.tendsto _).comp hπ2
    have hle : T π0 ≤ d := le_of_tendsto hlim (Eventually.of_forall fun n => by
      rw [hTn]; exact_mod_cast hdim _)
    have hTK : T π0 = (Module.finrank ℝ K : ℝ) := by
      show LinearMap.trace ℝ E π0.toLinearMap = _
      rw [hK0]; exact dA_trace_starProjection K
    rw [hTK] at hle
    rw [AffineSubspace.direction_mk']
    exact_mod_cast hle
  · rw [Metric.tendstoLocallyUniformly_iff]
    intro ε hε x
    refine ⟨ball x 1, ball_mem_nhds x one_pos, ?_⟩
    set δ : ℝ := ε / (2 * (‖x‖ + 1)) with hδ
    have hxpos : 0 < ‖x‖ + 1 := by positivity
    have hδpos : 0 < δ := by positivity
    have e1 := Metric.tendsto_nhds.1 hπ2 δ hδpos
    have e2 := Metric.tendsto_nhds.1 ho2' (ε / 2) (by positivity)
    filter_upwards [e1, e2] with n h1 h2
    intro y hy
    have hy' : ‖y‖ < ‖x‖ + 1 := by
      have := dist_triangle_left (0:E) x y
      rw [mem_ball] at hy
      calc ‖y‖ = dist y 0 := by simp
        _ ≤ dist y x + dist x 0 := dist_triangle _ _ _
        _ < 1 + ‖x‖ := by rw [dist_zero_right]; linarith
        _ = ‖x‖ + 1 := by ring
    show dist _ (infDist y (P (φ1 (φ2 n)) : Set E)) < ε
    rw [hQ, hform]
    rw [Real.dist_eq]
    have h3 : |‖(1 - π0) y - o0‖ - ‖(1 - π (φ1 (φ2 n))) y - o (φ1 (φ2 n))‖| ≤
        ‖π (φ1 (φ2 n)) - π0‖ * ‖y‖ + ‖o (φ1 (φ2 n)) - o0‖ := by
      refine (abs_norm_sub_norm_le _ _).trans ?_
      have : (1 - π0) y - o0 - ((1 - π (φ1 (φ2 n))) y - o (φ1 (φ2 n))) =
          (π (φ1 (φ2 n)) - π0) y + (o (φ1 (φ2 n)) - o0) := by
        simp; abel
      rw [this]
      refine (norm_add_le _ _).trans ?_
      gcongr
      exact (π (φ1 (φ2 n)) - π0).le_opNorm y
    have h4 : ‖π (φ1 (φ2 n)) - π0‖ * ‖y‖ ≤ ε / 2 := by
      rw [dist_eq_norm] at h1
      calc ‖π (φ1 (φ2 n)) - π0‖ * ‖y‖ ≤ δ * (‖x‖ + 1) := by
            gcongr
        _ = ε / 2 := by rw [hδ]; field_simp
    rw [dist_eq_norm] at h2
    linarith

end
end Existence
end EinsteinSmallDiameter
