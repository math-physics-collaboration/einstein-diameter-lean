import EinsteinSmallDiameter.Construction.PrequantumDoubleQAux2

/-!
# Smoothness of the doubling map and local sections (helpers for `dbl_induced`, `dbl_swap`)

`dbl_smooth_at`: `n ↦ dbl (F₁ n) (F₂ n)` is smooth at `n₀` for maps smooth at `n₀` with compatible values.
`dbl_section`: near each point of the doubled bundle there are smooth maps `F₁, F₂` into `P` with `dbl (F₁ x) (F₂ x) = x`.
-/

open scoped ContDiff Manifold Topology

namespace EinsteinSmallDiameter.Construction.PrequantumCert

open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction

namespace EngineAData

/-- Smoothness of `n ↦ dbl (F₁ n) (F₂ n)` for maps `F₁, F₂ : N → P` smooth at `n₀` with compatible values. -/
theorem dbl_smooth_at {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {N : Type*} [TopologicalSpace N]
    [ChartedSpace EN N] (D : EngineAData) (hF2 : FormEquivariant D.F) (FL : Form2) (hFL : FL = (2 : ℝ) • D.F)
    (m : ℕ) (hm : toE6 (sigma D.o) ∈ Metric.ball (D.b m) (D.r m))
    (F₁ F₂ : N → D.P) (n₀ : N) (h₁ : ContMDiffAt 𝓘(ℝ, EN) 𝓘(ℝ, E7) ∞ F₁ n₀)
    (h₂ : ContMDiffAt 𝓘(ℝ, EN) 𝓘(ℝ, E7) ∞ F₂ n₀) (hc : ∀ᶠ n in 𝓝 n₀, D.compat (F₁ n) (F₂ n)) :
    ContMDiffAt 𝓘(ℝ, EN) 𝓘(ℝ, E7) ∞ (fun n => D.dbl FL hFL m (F₁ n) (F₂ n)) n₀ := by
  obtain ⟨g₁, hg₁, he₁⟩ := D.dq_lift F₁ n₀ h₁
  obtain ⟨g₂, hg₂, he₂⟩ := D.dq_lift F₂ n₀ h₂
  have hcpt : ∀ n, D.compat (F₁ n) (F₂ n) → D.qmk (g₁ n) = F₁ n → D.qmk (g₂ n) = F₂ n →
      toE6.symm (D.base (g₂ n)) = sigma (toE6.symm (D.base (g₁ n))) := by
    intro n hct e1 e2
    have := hct
    rw [← e1, ← e2] at this
    exact this
  have hc0 := hcpt n₀ hc.self_of_nhds he₁.self_of_nhds he₂.self_of_nhds
  obtain ⟨M, b0, K, hG, hψ, hψd, hRel⟩ := D.dq_local hF2 m hm (g₁ n₀).2 (g₂ n₀).2 hc0
  set i := D.idx (g₁ n₀ : E7) with hi
  set k := D.idx (g₂ n₀ : E7) with hk
  generalize D.ψD M b0 i k (D.base (g₁ n₀ : E7)) = ψ at hψ hψd hRel
  have hW1 : ∀ᶠ n in 𝓝 n₀, (g₁ n : E7) ∈ D.W i :=
    (continuous_subtypeVal.continuousAt.comp hg₁.continuousAt).eventually_mem
      ((D.isOpen_W i).mem_nhds (D.mem_W_idx (g₁ n₀).2))
  have hW2 : ∀ᶠ n in 𝓝 n₀, (g₂ n : E7) ∈ D.W k :=
    (continuous_subtypeVal.continuousAt.comp hg₂.continuousAt).eventually_mem
      ((D.isOpen_W k).mem_nhds (D.mem_W_idx (g₂ n₀).2))
  let ζ : N → E7 := fun n => (g₁ n : E7) + (K - ψ (D.baseL i (g₁ n : E7)) - D.fib (g₂ n : E7)) • engineA_ev
  have hmem : ∀ n, ζ n ∈ D.Qset := fun n => (D.Qset_add_ev _ _).2 (g₁ n).2
  let ζQ : N → (D.dblD FL hFL).Q := fun n => ⟨ζ n, hmem n⟩
  have h1 : ContMDiffAt 𝓘(ℝ, EN) 𝓘(ℝ, E7) ∞ (fun n => (g₁ n : E7)) n₀ :=
    contMDiff_subtypeVal.contMDiffAt.comp n₀ hg₁
  have h2 : ContMDiffAt 𝓘(ℝ, EN) 𝓘(ℝ, E7) ∞ (fun n => (g₂ n : E7)) n₀ :=
    contMDiff_subtypeVal.contMDiffAt.comp n₀ hg₂
  have hbL : D.base (g₁ n₀ : E7) = D.baseL i (g₁ n₀ : E7) := D.base_eq_baseL (D.mem_W_idx (g₁ n₀).2)
  have hψ2 : ContDiffAt ℝ ∞ ψ (D.baseL i (g₁ n₀ : E7)) := by rw [← hbL]; exact hψ
  have hψ' : ContMDiffAt 𝓘(ℝ, EN) 𝓘(ℝ, ℝ) ∞ (fun n => ψ (D.baseL i (g₁ n : E7))) n₀ :=
    hψ2.comp_contMDiffAt (g := ψ) (f := fun n => D.baseL i (g₁ n : E7))
      ((D.baseL_contDiff i).contDiffAt.comp_contMDiffAt h1)
  have hfib : ContMDiffAt 𝓘(ℝ, EN) 𝓘(ℝ, ℝ) ∞ (fun n => D.fib (g₂ n : E7)) n₀ :=
    engineA_sndL.contDiff.contDiffAt.comp_contMDiffAt h2
  have hζ : ContMDiffAt 𝓘(ℝ, EN) 𝓘(ℝ, E7) ∞ ζ n₀ :=
    h1.add (((contMDiffAt_const.sub hψ').sub hfib).smul contMDiffAt_const)
  have hζQ : ContMDiffAt 𝓘(ℝ, EN) 𝓘(ℝ, E7) ∞ ζQ n₀ :=
    (ContMDiffAt.subtypeVal_comp_iff (D.dblD FL hFL).Q ζQ n₀).mp hζ
  have hdbl : ∀ᶠ n in 𝓝 n₀, D.dbl FL hFL m (F₁ n) (F₂ n) = (D.dblD FL hFL).qmk (ζQ n) := by
    filter_upwards [hc, he₁, he₂, hW1, hW2] with n hct e1 e2 w1 w2
    rw [← e1, ← e2]
    exact D.dbl_qmk hF2 FL hFL m (z := g₁ n) (z' := g₂ n) (zL := ζQ n) (hRel _ _ w1 w2 (hcpt n hct e1 e2))
  exact (((D.dblD FL hFL).contMDiff_mk (ζQ n₀)).comp_of_eq hζQ rfl).congr_of_eventuallyEq hdbl


/-- Local smooth sections of `dbl`: near every point `x₀` of the doubled bundle there are maps `F₁, F₂` into `P`, smooth
at `x₀`, with compatible values and `dbl (F₁ x) (F₂ x) = x`. -/
theorem dbl_section (D : EngineAData) (hF2 : FormEquivariant D.F) (FL : Form2) (hFL : FL = (2 : ℝ) • D.F)
    (m : ℕ) (hm : toE6 (sigma D.o) ∈ Metric.ball (D.b m) (D.r m)) (x₀ : (D.dblD FL hFL).P) :
    ∃ F₁ F₂ : (D.dblD FL hFL).P → D.P, ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ F₁ x₀ ∧
      ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ F₂ x₀ ∧
      ∀ᶠ x in 𝓝 x₀, D.compat (F₁ x) (F₂ x) ∧ D.dbl FL hFL m (F₁ x) (F₂ x) = x := by
  classical
  obtain ⟨ζ₀, rfl⟩ := (D.dblD FL hFL).qmk_surjective x₀
  obtain ⟨z, hz, z', hz', hR⟩ := D.relD_surj m hm ζ₀.2
  have hc0 : toE6.symm (D.base z') = sigma (toE6.symm (D.base z)) := hR.1
  have hbz : D.base (ζ₀ : E7) = D.base z := hR.2.1
  have hiz : D.idx (ζ₀ : E7) = D.idx z := hR.2.2.1
  obtain ⟨M, b0, K, hG, hψ, hψd, hRel⟩ := D.dq_local hF2 m hm hz hz' hc0
  set i := D.idx z with hi
  set k := D.idx z' with hk
  generalize D.ψD M b0 i k (D.base z) = ψ at hψ hψd hRel
  have hbz' : D.base z' = M (D.base z) + b0 := by
    have := congrArg toE6 hc0
    rwa [toE6.apply_symm_apply, hG] at this
  have hζW : (ζ₀ : E7) ∈ D.W i := by
    have := D.mem_W_idx (ζ₀.2 : (ζ₀ : E7) ∈ D.Qset); rwa [hiz] at this
  have hbL0 : D.baseL i (ζ₀ : E7) = D.base z := by rw [← D.base_eq_baseL hζW, hbz]
  let w' : E7 → E7 := fun w => engineA_e67 (M (D.baseL i w) + b0 + D.τ k, K - ψ (D.baseL i w))
  have hw'cd : ContDiffAt ℝ ∞ w' (ζ₀ : E7) := by
    have hψ2 : ContDiffAt ℝ ∞ ψ (D.baseL i (ζ₀ : E7)) := by rw [hbL0]; exact hψ
    refine engineA_e67.contDiff.contDiffAt.comp (ζ₀ : E7) (ContDiffAt.prodMk ?_ ?_)
    · exact (((M.contDiff.contDiffAt).comp (ζ₀ : E7) (D.baseL_contDiff i).contDiffAt).add contDiffAt_const).add
        contDiffAt_const
    · exact contDiffAt_const.sub (hψ2.comp (ζ₀ : E7) (D.baseL_contDiff i).contDiffAt)
  have hbasew' : ∀ w, D.baseL k (w' w) = M (D.baseL i w) + b0 := fun w => by
    simp [w', baseL, fstL_e67]
  have hfibw' : ∀ w, D.fib (w' w) = K - ψ (D.baseL i w) := fun w => by
    simp [w', fib, sndL_e67]
  have hwk0 : w' (ζ₀ : E7) ∈ D.W k := by
    show D.baseL k (w' (ζ₀ : E7)) ∈ Metric.ball (D.b k) (D.r k)
    rw [hbasew', hbL0, ← hbz']; exact D.base_mem hz'
  have hl : IsLocalDiffeomorphAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (D.dblD FL hFL).qmk ζ₀ :=
    (D.dblD FL hFL).isLocalDiffeomorph_mk ζ₀
  have hℓ0 : hl.localInverse ((D.dblD FL hFL).qmk ζ₀) = ζ₀ := hl.localInverse_left_inv hl.localInverse_mem_target
  have hℓs : ∀ᶠ x in 𝓝 ((D.dblD FL hFL).qmk ζ₀), x ∈ hl.localInverse.source :=
    hl.localInverse_open_source.mem_nhds hl.localInverse_mem_source
  have hℓm : ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ hl.localInverse ((D.dblD FL hFL).qmk ζ₀) :=
    hl.contMDiffAt_localInverse
  let toQ : (D.dblD FL hFL).Q → D.Q := fun y => ⟨y.1, y.2⟩
  have htoQ : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ toQ := fun y =>
    (ContMDiffAt.subtypeVal_comp_iff D.Q toQ y).mp contMDiff_subtypeVal.contMDiffAt
  let X : (D.dblD FL hFL).P → E7 := fun x => (hl.localInverse x : E7)
  have hXm : ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ X ((D.dblD FL hFL).qmk ζ₀) :=
    contMDiff_subtypeVal.contMDiffAt.comp _ hℓm
  have hX0 : X ((D.dblD FL hFL).qmk ζ₀) = ζ₀ := by simp only [X, hℓ0]
  let Gq : (D.dblD FL hFL).P → D.Q := fun x => if h : w' (X x) ∈ D.Qset then ⟨w' (X x), h⟩ else ⟨z', hz'⟩
  have hGqx : ∀ x, ∀ h : w' (X x) ∈ D.Qset, ((Gq x : D.Q) : E7) = w' (X x) := fun x h => by
    simp [Gq, h]
  have hw'cd' : ContDiffAt ℝ ∞ w' (X ((D.dblD FL hFL).qmk ζ₀)) := by rw [hX0]; exact hw'cd
  have hcomp : ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (fun x => w' (X x)) ((D.dblD FL hFL).qmk ζ₀) :=
    hw'cd'.comp_contMDiffAt hXm
  have hWi : ∀ᶠ x in 𝓝 ((D.dblD FL hFL).qmk ζ₀), X x ∈ D.W i :=
    hXm.continuousAt.eventually_mem ((D.isOpen_W i).mem_nhds (by rw [hX0]; exact hζW))
  have hWk : ∀ᶠ x in 𝓝 ((D.dblD FL hFL).qmk ζ₀), w' (X x) ∈ D.W k :=
    hcomp.continuousAt.eventually_mem ((D.isOpen_W k).mem_nhds (by simp only [hX0]; exact hwk0))
  have hval : (fun x => ((Gq x : D.Q) : E7)) =ᶠ[𝓝 ((D.dblD FL hFL).qmk ζ₀)] fun x => w' (X x) := by
    filter_upwards [hWk] with x hx
    exact hGqx x (Set.mem_iUnion.2 ⟨k, hx⟩)
  have hGq : ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Gq ((D.dblD FL hFL).qmk ζ₀) :=
    (ContMDiffAt.subtypeVal_comp_iff D.Q Gq _).mp (hcomp.congr_of_eventuallyEq hval)
  refine ⟨fun x => D.qmk (toQ (hl.localInverse x)), fun x => D.qmk (Gq x), ?_, ?_, ?_⟩
  · exact (D.contMDiff_mk.contMDiffAt).comp _ (htoQ.contMDiffAt.comp _ hℓm)
  · exact (D.contMDiff_mk.contMDiffAt).comp _ hGq
  · filter_upwards [hℓs, hWi, hWk] with x hxs hwi hwk
    have hmem : w' (X x) ∈ D.Qset := Set.mem_iUnion.2 ⟨k, hwk⟩
    have e : ((Gq x : D.Q) : E7) = w' (X x) := hGqx x hmem
    have hcompat : toE6.symm (D.base (w' (X x))) = sigma (toE6.symm (D.base (X x))) := by
      rw [D.base_eq_baseL hwk, hbasew', D.base_eq_baseL hwi, ← hG, toE6.symm_apply_apply]
    have hrel := hRel (X x) (w' (X x)) hwi hwk hcompat
    rw [hfibw', sub_self, zero_smul, add_zero] at hrel
    refine ⟨?_, ?_⟩
    · show (D.proj (D.qmk (Gq x)) : H) = sigma (D.proj (D.qmk (toQ (hl.localInverse x))) : H)
      show toE6.symm (D.base ((Gq x : D.Q) : E7)) = sigma (toE6.symm (D.base (X x)))
      rw [e]; exact hcompat
    · have h := D.dbl_qmk hF2 FL hFL m (z := toQ (hl.localInverse x)) (z' := Gq x) (zL := hl.localInverse x)
        (by rw [e]; exact hrel)
      show D.dbl FL hFL m (D.qmk (toQ (hl.localInverse x))) (D.qmk (Gq x)) = x
      rw [h]; exact hl.localInverse_right_inv hxs

end EngineAData
end EinsteinSmallDiameter.Construction.PrequantumCert
