import EinsteinSmallDiameter.Construction.PrequantumDoubleQAux1

/-!
# `dbl_theta'` (the connection identity of the doubling, with the hypothesis `hm`)

Helpers `dq_A_dbl`, `dq_lift_curve`, `dq_vel` and the theorem `dbl_theta'`: `dbl_theta` of `PrequantumDoubleQ.lean` with the
extra hypothesis `hm` (needed so that `dbl` is not a junk value), from `dq_local`.
-/

open scoped ContDiff Manifold Topology

namespace EinsteinSmallDiameter.Construction.PrequantumCert

open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction

theorem dq_flat_smul (c : ℝ) (G : Form2) : engineA_flat (c • G) = c • engineA_flat G := by
  classical
  funext z
  rw [Pi.smul_apply]
  unfold engineA_flat
  by_cases h : toE6.symm z ∈ Hcirc
  · simp [h]; rfl
  · simp [h]

theorem dq_prim_smul (c : ℝ) (G : Form2) (x : E6) : engineA_prim (c • G) x = c • engineA_prim G x := by
  unfold engineA_prim
  rw [dq_flat_smul, TauCeti.poincareHomotopy_smul]

namespace EngineAData

theorem dq_A_dbl (D : EngineAData) (FL : Form2) (hFL : FL = (2 : ℝ) • D.F) (i : ℕ) (y : E6) :
    (D.dblD FL hFL).A i y = (2 : ℝ) • D.A i y := by
  show engineA_prim FL (D.b i) y = _
  rw [hFL, dq_prim_smul]; rfl

/-- Lift a map `N → P` that is smooth at `n₀` through `qmk` near `n₀`. -/
theorem dq_lift {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {N : Type*} [TopologicalSpace N]
    [ChartedSpace EN N] (D : EngineAData) (γ : N → D.P) (n₀ : N)
    (hγ : ContMDiffAt 𝓘(ℝ, EN) 𝓘(ℝ, E7) ∞ γ n₀) :
    ∃ g : N → D.Q, ContMDiffAt 𝓘(ℝ, EN) 𝓘(ℝ, E7) ∞ g n₀ ∧ ∀ᶠ n in 𝓝 n₀, D.qmk (g n) = γ n := by
  obtain ⟨z, hz⟩ := D.qmk_surjective (γ n₀)
  have hl : IsLocalDiffeomorphAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ D.qmk z := D.isLocalDiffeomorph_mk z
  refine ⟨hl.localInverse ∘ γ, ?_, ?_⟩
  · have h1 := hl.contMDiffAt_localInverse
    rw [hz] at h1
    exact h1.comp n₀ hγ
  · have h2 : ∀ᶠ n in 𝓝 n₀, γ n ∈ hl.localInverse.source := by
      have : hl.localInverse.source ∈ 𝓝 (γ n₀) := by
        rw [← hz]
        exact hl.localInverse_open_source.mem_nhds hl.localInverse_mem_source
      exact hγ.continuousAt.eventually_mem this
    filter_upwards [h2] with n ht
    exact hl.localInverse_right_inv ht

/-- Velocity of a curve through `qmk`: `θ(γ') = θ0 (g') ` for a local lift `g`. -/
theorem dq_vel (D : EngineAData) (γ : ℝ → D.P) (g : ℝ → D.Q) (t₀ : ℝ)
    (hg : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) ∞ g t₀) (hev : ∀ᶠ t in 𝓝 t₀, D.qmk (g t) = γ t) :
    D.θ.val (γ t₀) ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) γ t₀ (1 : ℝ)] =
      D.θ0 (g t₀) ![fderiv ℝ (fun t => ((g t : D.Q) : E7)) t₀ 1] := by
  have hθ : TauCeti.SmoothForm.mpullback D.qmk D.contMDiff_mk D.θ = D.θQ := D.exists_θ.choose_spec
  have hθq : ∀ (z' : D.Q) (w : E7), D.θ.val (D.qmk z') ![mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) D.qmk z' w] = D.θ0 z' ![w] := by
    intro z' w
    have h2 := TauCeti.SmoothForm.mpullback_apply_one D.qmk D.contMDiff_mk D.θ z' w
    have h3 := congrArg (fun form : TauCeti.SmoothForm 𝓘(ℝ, E7) D.Q ℝ 1 => form.val z' ![w]) hθ
    exact h2.symm.trans h3
  have hγt : γ t₀ = D.qmk (g t₀) := (hev.self_of_nhds).symm
  have hd1 : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) D.qmk (g t₀) :=
    ((D.contMDiff_mk) _).mdifferentiableAt (by simp)
  have hd2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) g t₀ := hg.mdifferentiableAt (by simp)
  have e1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) γ t₀ (1 : ℝ) =
      mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) D.qmk (g t₀) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) g t₀ (1 : ℝ)) := by
    have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) γ t₀ = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) (D.qmk ∘ g) t₀ :=
      (Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E7)) (hev.mono fun t h => h.symm))
    rw [h3, mfderiv_comp t₀ hd1 hd2]
    rfl
  have e2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) g t₀ (1 : ℝ) = fderiv ℝ (fun t => ((g t : D.Q) : E7)) t₀ 1 := by
    have h1 := TauCeti.Manifold.mfderiv_subtype_val_comp_apply (U := D.Q) (I := 𝓘(ℝ, E7))
      (J := 𝓘(ℝ, ℝ)) (f := g) (x := t₀) (1 : ℝ)
    rw [← h1, mfderiv_eq_fderiv]
    rfl
  rw [e1, hγt]
  refine (hθq (g t₀) _).trans ?_
  rw [e2]


theorem dbl_theta_at (D : EngineAData) (hF2 : FormEquivariant D.F) (FL : Form2) (hFL : FL = (2 : ℝ) • D.F) (m : ℕ)
    (hm : toE6 (sigma D.o) ∈ Metric.ball (D.b m) (D.r m))
    (γ₁ γ₂ : ℝ → D.P) (t₀ : ℝ) (h₁ : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) ∞ γ₁ t₀)
    (h₂ : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) ∞ γ₂ t₀) (hc : ∀ᶠ t in 𝓝 t₀, D.compat (γ₁ t) (γ₂ t)) :
    ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) ∞ (fun t => D.dbl FL hFL m (γ₁ t) (γ₂ t)) t₀ ∧
      (D.dblD FL hFL).θ.val (D.dbl FL hFL m (γ₁ t₀) (γ₂ t₀))
        ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) (fun t => D.dbl FL hFL m (γ₁ t) (γ₂ t)) t₀ (1 : ℝ)] =
      D.θ.val (γ₁ t₀) ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) γ₁ t₀ (1 : ℝ)] -
        D.θ.val (γ₂ t₀) ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) γ₂ t₀ (1 : ℝ)] := by
  obtain ⟨g₁, hg₁, he₁⟩ := D.dq_lift γ₁ t₀ h₁
  obtain ⟨g₂, hg₂, he₂⟩ := D.dq_lift γ₂ t₀ h₂
  have hcpt : ∀ t, D.compat (γ₁ t) (γ₂ t) → D.qmk (g₁ t) = γ₁ t → D.qmk (g₂ t) = γ₂ t →
      toE6.symm (D.base (g₂ t)) = sigma (toE6.symm (D.base (g₁ t))) := by
    intro t hct e1 e2
    have := hct
    rw [← e1, ← e2] at this
    exact this
  have hc0 := hcpt t₀ hc.self_of_nhds he₁.self_of_nhds he₂.self_of_nhds
  obtain ⟨M, b0, K, hG, hψ, hψd, hRel⟩ := D.dq_local hF2 m hm (g₁ t₀).2 (g₂ t₀).2 hc0
  set i := D.idx (g₁ t₀ : E7) with hi
  set k := D.idx (g₂ t₀ : E7) with hk
  generalize D.ψD M b0 i k (D.base (g₁ t₀ : E7)) = ψ at hψ hψd hRel
  have hW1 : ∀ᶠ t in 𝓝 t₀, (g₁ t : E7) ∈ D.W i :=
    (continuous_subtypeVal.continuousAt.comp hg₁.continuousAt).eventually_mem
      ((D.isOpen_W i).mem_nhds (D.mem_W_idx (g₁ t₀).2))
  have hW2 : ∀ᶠ t in 𝓝 t₀, (g₂ t : E7) ∈ D.W k :=
    (continuous_subtypeVal.continuousAt.comp hg₂.continuousAt).eventually_mem
      ((D.isOpen_W k).mem_nhds (D.mem_W_idx (g₂ t₀).2))
  let ζ : ℝ → E7 := fun t => (g₁ t : E7) + (K - ψ (D.baseL i (g₁ t : E7)) - D.fib (g₂ t : E7)) • engineA_ev
  have hmem : ∀ t, ζ t ∈ D.Qset := fun t => (D.Qset_add_ev _ _).2 (g₁ t).2
  let ζQ : ℝ → (D.dblD FL hFL).Q := fun t => ⟨ζ t, hmem t⟩
  have h1 : ContDiffAt ℝ ∞ (fun t => (g₁ t : E7)) t₀ :=
    contMDiffAt_iff_contDiffAt.1 (contMDiff_subtypeVal.contMDiffAt.comp t₀ hg₁)
  have h2 : ContDiffAt ℝ ∞ (fun t => (g₂ t : E7)) t₀ :=
    contMDiffAt_iff_contDiffAt.1 (contMDiff_subtypeVal.contMDiffAt.comp t₀ hg₂)
  have hbL : D.base (g₁ t₀ : E7) = D.baseL i (g₁ t₀ : E7) := D.base_eq_baseL (D.mem_W_idx (g₁ t₀).2)
  have hψ2 : ContDiffAt ℝ ∞ ψ (D.baseL i (g₁ t₀ : E7)) := by rw [← hbL]; exact hψ
  have hψ' : ContDiffAt ℝ ∞ (fun t => ψ (D.baseL i (g₁ t : E7))) t₀ :=
    hψ2.comp t₀ ((D.baseL_contDiff i).contDiffAt.comp t₀ h1)
  have hfib : ContDiffAt ℝ ∞ (fun t => D.fib (g₂ t : E7)) t₀ :=
    engineA_sndL.contDiff.contDiffAt.comp t₀ h2
  have hζ : ContDiffAt ℝ ∞ ζ t₀ :=
    h1.add (((contDiffAt_const.sub hψ').sub hfib).smul contDiffAt_const)
  have hζQ : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) ∞ ζQ t₀ :=
    (ContMDiffAt.subtypeVal_comp_iff (D.dblD FL hFL).Q ζQ t₀).mp (contMDiffAt_iff_contDiffAt.2 hζ)
  have hdbl : ∀ᶠ t in 𝓝 t₀, D.dbl FL hFL m (γ₁ t) (γ₂ t) = (D.dblD FL hFL).qmk (ζQ t) := by
    filter_upwards [hc, he₁, he₂, hW1, hW2] with t hct e1 e2 w1 w2
    rw [← e1, ← e2]
    exact D.dbl_qmk hF2 FL hFL m (z := g₁ t) (z' := g₂ t) (zL := ζQ t) (hRel _ _ w1 w2 (hcpt t hct e1 e2))
  refine ⟨(((D.dblD FL hFL).contMDiff_mk (ζQ t₀)).comp_of_eq hζQ rfl).congr_of_eventuallyEq hdbl, ?_⟩
  have hv1 := D.dq_vel γ₁ g₁ t₀ hg₁ he₁
  have hv2 := D.dq_vel γ₂ g₂ t₀ hg₂ he₂
  have hvL := (D.dblD FL hFL).dq_vel (fun t => D.dbl FL hFL m (γ₁ t) (γ₂ t)) ζQ t₀ hζQ
    (hdbl.mono fun t h => h.symm)
  rw [hvL, hv1, hv2]
  have ha : HasFDerivAt (fun t => (g₁ t : E7)) (fderiv ℝ (fun t => (g₁ t : E7)) t₀) t₀ :=
    (h1.differentiableAt (by simp)).hasFDerivAt
  have hb : HasFDerivAt (fun t => (g₂ t : E7)) (fderiv ℝ (fun t => (g₂ t : E7)) t₀) t₀ :=
    (h2.differentiableAt (by simp)).hasFDerivAt
  have hy : HasFDerivAt (fun t => D.baseL i (g₁ t : E7))
      (engineA_fstL.comp (fderiv ℝ (fun t => (g₁ t : E7)) t₀)) t₀ :=
    (D.hasFDerivAt_baseL i _).comp t₀ ha
  have hψa : HasFDerivAt (fun t => ψ (D.baseL i (g₁ t : E7)))
      ((fderiv ℝ ψ (D.baseL i (g₁ t₀ : E7))).comp
        (engineA_fstL.comp (fderiv ℝ (fun t => (g₁ t : E7)) t₀))) t₀ :=
    (hψ2.differentiableAt (by simp)).hasFDerivAt.comp t₀ hy
  have hf : HasFDerivAt (fun t => D.fib (g₂ t : E7))
      (engineA_sndL.comp (fderiv ℝ (fun t => (g₂ t : E7)) t₀)) t₀ :=
    engineA_sndL.hasFDerivAt.comp t₀ hb
  have hζd := ha.add ((((hasFDerivAt_const K t₀).sub hψa).sub hf).smul_const engineA_ev)
  have hζ1 : fderiv ℝ (fun t => ((ζQ t : (D.dblD FL hFL).Q) : E7)) t₀ = _ := hζd.fderiv
  have hbase_ev : ∀ᶠ t in 𝓝 t₀, D.baseL k (g₂ t : E7) = M (D.baseL i (g₁ t : E7)) + b0 := by
    filter_upwards [hc, he₁, he₂, hW1, hW2] with t hct e1 e2 w1 w2
    have h3 := congrArg toE6 (hcpt t hct e1 e2)
    rw [toE6.apply_symm_apply, hG, D.base_eq_baseL w1, D.base_eq_baseL w2] at h3
    exact h3
  have hy2 : HasFDerivAt (fun t => D.baseL k (g₂ t : E7))
      (engineA_fstL.comp (fderiv ℝ (fun t => (g₂ t : E7)) t₀)) t₀ :=
    (D.hasFDerivAt_baseL k _).comp t₀ hb
  have hy3 : HasFDerivAt (fun t => M (D.baseL i (g₁ t : E7)) + b0)
      (M.comp (engineA_fstL.comp (fderiv ℝ (fun t => (g₁ t : E7)) t₀))) t₀ :=
    (M.hasFDerivAt.comp t₀ hy).add_const b0
  have huniq := hy2.unique (hy3.congr_of_eventuallyEq hbase_ev)
  have hfst : engineA_fstL (fderiv ℝ (fun t => (g₂ t : E7)) t₀ 1) =
      M (engineA_fstL (fderiv ℝ (fun t => (g₁ t : E7)) t₀ 1)) := by
    have := DFunLike.congr_fun huniq 1
    simpa using this
  have hψd' : ∀ u, fderiv ℝ ψ (D.baseL i (g₁ t₀ : E7)) u =
      (1 / D.gs) * (D.A i (D.base (g₁ t₀ : E7)) ![u] + D.A k (D.base (g₂ t₀ : E7)) ![M u]) := by
    intro u; rw [← hbL]; exact hψd u
  have hidx : (D.dblD FL hFL).idx (ζQ t₀ : E7) = i := D.idx_add_ev _ _
  have hbase : (D.dblD FL hFL).base (ζQ t₀ : E7) = D.base (g₁ t₀ : E7) := D.base_add_ev _ _
  rw [hζ1, (D.dblD FL hFL).θ0_apply _ _, D.θ0_apply (g₁ t₀ : E7), D.θ0_apply (g₂ t₀ : E7), hidx, hbase,
    D.dq_A_dbl FL hFL]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply, map_add, map_smul, map_sub, map_neg,
    engineA_fstL_ev, engineA_sndL_ev, smul_eq_mul, zero_sub, ContinuousLinearMap.neg_apply, ContinuousLinearMap.coe_comp', Function.comp_apply, smul_zero, add_zero, mul_one, ContinuousAlternatingMap.smul_apply, hψd', hfst, ← hi, ← hk]
  have hg : D.gs ≠ 0 := D.hgs.ne'
  show D.gs * _ + _ = _
  field_simp
  ring

theorem dbl_theta' (D : EngineAData) (hF2 : FormEquivariant D.F) (FL : Form2) (hFL : FL = (2 : ℝ) • D.F) (m : ℕ)
    (hm : toE6 (sigma D.o) ∈ Metric.ball (D.b m) (D.r m))
    (γ₁ γ₂ : ℝ → D.P) (h₁ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) ∞ γ₁) (h₂ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) ∞ γ₂)
    (hc : ∀ t, D.compat (γ₁ t) (γ₂ t)) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) ∞ (fun t => D.dbl FL hFL m (γ₁ t) (γ₂ t)) ∧
    ∀ t, (D.dblD FL hFL).θ.val (D.dbl FL hFL m (γ₁ t) (γ₂ t))
        ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) (fun t => D.dbl FL hFL m (γ₁ t) (γ₂ t)) t (1 : ℝ)] =
      D.θ.val (γ₁ t) ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) γ₁ t (1 : ℝ)] -
        D.θ.val (γ₂ t) ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) γ₂ t (1 : ℝ)] :=
  ⟨fun t => (D.dbl_theta_at hF2 FL hFL m hm γ₁ γ₂ t (h₁ t) (h₂ t) (Filter.Eventually.of_forall hc)).1,
   fun t => (D.dbl_theta_at hF2 FL hFL m hm γ₁ γ₂ t (h₁ t) (h₂ t) (Filter.Eventually.of_forall hc)).2⟩

end EngineAData
end EinsteinSmallDiameter.Construction.PrequantumCert
