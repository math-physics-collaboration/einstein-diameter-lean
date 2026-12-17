import EinsteinSmallDiameter.Elliptic.LocalSystemsAux2
open scoped BesselPotentialSpace SchwartzMap ContDiff Distributions Manifold LineDeriv RealInnerProductSpace
namespace EinsteinSmallDiameter.Elliptic
open TauCeti MeasureTheory Filter Topology Metric Set

section Local
variable {n N : ℕ} {τ : Type*} {Ω : TopologicalSpace.Opens (CoordinateSpace n)}

/-- **Interior regularity for a square system in the sum-sum form.** -/
theorem isLocallySobolevAt_of_sum_sum (s : Finset τ) {k : τ → ℕ}
    (m : ∀ a, Fin (k a) → CoordinateSpace n) {M : ℕ} (hk : ∀ a ∈ s, k a ≤ M)
    {c : Fin N → Fin N → τ → ℂ} {g : Fin N → Fin N → τ → CoordinateSpace n → ℝ}
    (hg : ∀ i j a, ContDiff ℝ ∞ (g i j a)) (T : Fin N → 𝓓'(Ω, ℂ)) {x : CoordinateSpace n}
    {σ : ℝ}
    (hσ : ∀ ξ, ξ ≠ 0 → (sysMat s m M
      (fun p y => c p.1 p.2.1 p.2.2 * (g p.1 p.2.1 p.2.2 y : ℂ)) x ξ).det ≠ 0)
    (hP : ∀ j, (∑ i, ∑ a ∈ s, c i j a • Distribution.smulLeftCLM (hg i j a) (∂^{m a} (T i))).IsLocallySobolevAt σ x) :
    ∀ i, (T i).IsLocallySobolevAt (σ + M) x := by
  intro i0
  have hxΩ : x ∈ Ω := (Distribution.isLocallyMemSobolevAt_two_iff.2 (hP i0)).mem
  set γ : Fin N × Fin N × τ → CoordinateSpace n → ℂ :=
    fun p y => c p.1 p.2.1 p.2.2 * (g p.1 p.2.1 p.2.2 y : ℂ) with hγdef
  have hγ : ∀ p, ContDiff ℝ ∞ (γ p) := fun p =>
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hg _ _ _))
  have hell := eventually_forall_det_sysMat_ne_zero s m M (fun p => (hγ p).continuous) hσ
  choose Uj hUj hUjs using fun j => (hP j).exists_nhds_forall_memSobolev_cutoffTempered
  have hU : (⋂ j, Uj j) ∈ 𝓝 x := Filter.iInter_mem.2 hUj
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1
    (inter_mem (inter_mem hU hell) (Ω.isOpen.mem_nhds hxΩ))
  have hεΩ : ball x ε ⊆ Ω := fun y hy => (hεU hy).2
  have hεUj : ball x ε ⊆ ⋂ j, Uj j := fun y hy => (hεU hy).1.1
  obtain ⟨ψ, -, hψ1, hψs⟩ := TestFunction.exists_cutoff_tsupport_subset (n := ⊤)
    (isCompact_closedBall x (ε / 4)) isOpen_ball (closedBall_subset_ball (by linarith))
    ((ball_subset_ball (by linarith : ε / 2 ≤ ε)).trans hεΩ)
  obtain ⟨χ, -, hχ1, -⟩ := TestFunction.exists_cutoff_tsupport_subset (n := ⊤)
    (isCompact_closedBall x (ε / 2)) isOpen_ball (closedBall_subset_ball (by linarith)) hεΩ
  set ψ' : 𝓓(Ω, ℂ) := TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM ψ
  have hψ' : tsupport ψ' ⊆ ball x (ε / 2) := by
    rw [TestFunction.postcompCLM_apply]
    exact (tsupport_comp_subset (map_zero _) _).trans hψs
  have hχ (K : Set (CoordinateSpace n)) (hK : K ⊆ closedBall x (ε / 2)) :
      ∀ y ∈ K, (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM χ) y = 1 := fun y hy ↦ by
    simp [(hχ1.self_of_nhdsSet y (hK hy))]
  obtain ⟨β, hβ, R, hR, hβx⟩ := exists_isEllipticAbove_sys s m hk hγ
    (by positivity : 0 < ε / 4) (by linarith) (fun y hy => (hεU hy).1.2)
  refine Distribution.isLocallyMemSobolevAt_two_iff.1
    (Distribution.isLocallyMemSobolevAt_iff.2 ⟨ball x (ε / 4), ball_mem_nhds x (by positivity),
      (ball_subset_ball (by linarith)).trans hεΩ, fun φ hφs ↦ ?_⟩)
  have hbψ : ∀ᶠ y in 𝓝ˢ (tsupport φ), ψ' y = 1 ∧
      ∀ p : Fin N × Fin N × τ, β p y = c p.1 p.2.1 p.2.2 * (g p.1 p.2.1 p.2.2 y : ℂ) := by
    filter_upwards [nhdsSet_mono (hφs.trans ball_subset_closedBall) hψ1,
      (isOpen_ball.mem_nhdsSet.2 hφs)] with y hy hyb
    exact ⟨by simp [ψ', hy], fun p => hβx y (ball_subset_closedBall hyb) p⟩
  exact core_sys s m hk hg T (χ := TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM χ)
    (ψ := ψ') (φ := φ) (hχ _ (hψ'.trans ball_subset_closedBall))
    (hχ _ (hφs.trans ((ball_subset_ball (by linarith)).trans ball_subset_closedBall)))
    hβ hR hbψ (fun j => hUjs j ψ' fun y hy =>
      mem_iInter.1 (hεUj ((ball_subset_ball (by linarith)) (hψ' hy))) j) i0

end Local
end EinsteinSmallDiameter.Elliptic
