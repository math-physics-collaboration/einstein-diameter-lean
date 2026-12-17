import EinsteinSmallDiameter.Construction.PrequantumDoubleQAux3

/-!
# Tangent-vector form of the connection identity of the doubling (helpers for `dbl_induced`, `dbl_swap`)

`dq_curve`: every tangent vector of `P` is the velocity of a smooth curve. `dbl_theta_vec`: for maps `F₁, F₂` from the
doubled bundle into `P` smooth at `x₀` with compatible values, `θ_L (d (dbl ∘ (F₁, F₂)) v) = θ(d F₁ v) − θ(d F₂ v)`.
-/

open scoped ContDiff Manifold Topology

namespace EinsteinSmallDiameter.Construction.PrequantumCert

open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction

namespace EngineAData

/-- A smooth curve through `qmk ζ₀` with velocity `d qmk ζ₀ u`. -/
theorem dq_curve (E : EngineAData) (ζ₀ : E.Q) (u : E7) :
    ∃ c : ℝ → E.P, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) ∞ c 0 ∧ c 0 = E.qmk ζ₀ ∧
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) c 0 (1 : ℝ) = mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) E.qmk ζ₀ u := by
  classical
  let cQ : ℝ → E.Q := fun s => if h : (ζ₀ : E7) + s • u ∈ E.Qset then ⟨(ζ₀ : E7) + s • u, h⟩ else ζ₀
  have hmem0 : (ζ₀ : E7) + (0 : ℝ) • u ∈ E.Qset := by rw [zero_smul, add_zero]; exact ζ₀.2
  have hev : (fun s => ((cQ s : E.Q) : E7)) =ᶠ[𝓝 (0 : ℝ)] fun s => (ζ₀ : E7) + s • u := by
    have hopen : ∀ᶠ s in 𝓝 (0 : ℝ), (ζ₀ : E7) + s • u ∈ E.Qset :=
      (E.isOpen_Qset.preimage (by fun_prop : Continuous fun s : ℝ => (ζ₀ : E7) + s • u)).mem_nhds hmem0
    filter_upwards [hopen] with s hs
    simp [cQ, hs]
  have hcd : ContDiffAt ℝ ∞ (fun s : ℝ => (ζ₀ : E7) + s • u) 0 := by fun_prop
  have hcQ : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) ∞ cQ 0 :=
    (ContMDiffAt.subtypeVal_comp_iff E.Q cQ 0).mp
      ((contMDiffAt_iff_contDiffAt.2 hcd).congr_of_eventuallyEq hev)
  have hcQ0 : cQ 0 = ζ₀ := by simp [cQ]
  have hderQ : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) cQ 0 (1 : ℝ) = u := by
    have h1 := TauCeti.Manifold.mfderiv_subtype_val_comp_apply (U := E.Q) (I := 𝓘(ℝ, E7))
      (J := 𝓘(ℝ, ℝ)) (f := cQ) (x := 0) (1 : ℝ)
    rw [← h1, mfderiv_eq_fderiv]
    have := hev.fderiv_eq (𝕜 := ℝ)
    show (fderiv ℝ (Subtype.val ∘ cQ) 0) 1 = u
    rw [show (Subtype.val ∘ cQ) = fun s => ((cQ s : E.Q) : E7) from rfl, this]
    have hd : HasFDerivAt (fun s : ℝ => (ζ₀ : E7) + s • u) ((ContinuousLinearMap.id ℝ ℝ).smulRight u) 0 :=
      ((hasFDerivAt_id (0 : ℝ)).smul_const u).const_add (ζ₀ : E7)
    rw [hd.fderiv]
    simp
  refine ⟨E.qmk ∘ cQ, ?_, by simp [hcQ0], ?_⟩
  · exact (E.contMDiff_mk.contMDiffAt).comp 0 hcQ
  · have hd1 : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) E.qmk (cQ 0) :=
      (E.contMDiff_mk _).mdifferentiableAt (by simp)
    have hd2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) cQ 0 := hcQ.mdifferentiableAt (by simp)
    rw [mfderiv_comp 0 hd1 hd2]
    show mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) E.qmk (cQ 0) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) cQ 0 (1 : ℝ)) = _
    rw [hderQ, hcQ0]


theorem dq_mfderiv_surj (E : EngineAData) (ζ₀ : E.Q) (v : E7) :
    ∃ u : E7, mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) E.qmk ζ₀ u = v :=
  (E.isLocalDiffeomorph_mk.isInvertible_mfderiv (by simp) ζ₀).surjective v

/-- **θ-identity along tangent vectors** for `dbl ∘ (F₁, F₂)` with `F₁, F₂` smooth maps from the doubled bundle. -/
theorem dbl_theta_vec (D : EngineAData) (hF2 : FormEquivariant D.F) (FL : Form2) (hFL : FL = (2 : ℝ) • D.F)
    (m : ℕ) (hm : toE6 (sigma D.o) ∈ Metric.ball (D.b m) (D.r m))
    (F₁ F₂ : (D.dblD FL hFL).P → D.P) (x₀ : (D.dblD FL hFL).P)
    (h₁ : ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ F₁ x₀) (h₂ : ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ F₂ x₀)
    (hc : ∀ᶠ x in 𝓝 x₀, D.compat (F₁ x) (F₂ x)) (v : E7) :
    (D.dblD FL hFL).θ.val (D.dbl FL hFL m (F₁ x₀) (F₂ x₀))
        ![mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun x => D.dbl FL hFL m (F₁ x) (F₂ x)) x₀ v] =
      D.θ.val (F₁ x₀) ![mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) F₁ x₀ v] -
        D.θ.val (F₂ x₀) ![mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) F₂ x₀ v] := by
  obtain ⟨ζ₀, rfl⟩ := (D.dblD FL hFL).qmk_surjective x₀
  obtain ⟨u, hu⟩ := (D.dblD FL hFL).dq_mfderiv_surj ζ₀ v
  obtain ⟨c, hcm, hc0, hcd⟩ := (D.dblD FL hFL).dq_curve ζ₀ u
  have hG := D.dbl_smooth_at hF2 FL hFL m hm F₁ F₂ _ h₁ h₂ hc
  have hγ₁ : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) ∞ (F₁ ∘ c) 0 := h₁.comp_of_eq hcm hc0
  have hγ₂ : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) ∞ (F₂ ∘ c) 0 := h₂.comp_of_eq hcm hc0
  have hcc : ∀ᶠ s in 𝓝 (0 : ℝ), D.compat (F₁ (c s)) (F₂ (c s)) := by
    have := hcm.continuousAt.tendsto
    rw [hc0] at this
    exact this.eventually hc
  have key := (D.dbl_theta_at hF2 FL hFL m hm (F₁ ∘ c) (F₂ ∘ c) 0 hγ₁ hγ₂ hcc).2
  have hcd' : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) c 0 (1 : ℝ) = v := by rw [hcd, hu]
  have hdc : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) c 0 := hcm.mdifferentiableAt (by simp)
  have e1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) (F₁ ∘ c) 0 (1 : ℝ) = mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) F₁ ((D.dblD FL hFL).qmk ζ₀) v := by
    rw [mfderiv_comp_of_eq (h₁.mdifferentiableAt (by simp)) hdc hc0]
    show mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) F₁ (c 0) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) c 0 (1 : ℝ)) = _
    rw [hcd', hc0]
  have e2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) (F₂ ∘ c) 0 (1 : ℝ) = mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) F₂ ((D.dblD FL hFL).qmk ζ₀) v := by
    rw [mfderiv_comp_of_eq (h₂.mdifferentiableAt (by simp)) hdc hc0]
    show mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) F₂ (c 0) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) c 0 (1 : ℝ)) = _
    rw [hcd', hc0]
  have e3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) (fun s => D.dbl FL hFL m ((F₁ ∘ c) s) ((F₂ ∘ c) s)) 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun x => D.dbl FL hFL m (F₁ x) (F₂ x)) ((D.dblD FL hFL).qmk ζ₀) v := by
    have := mfderiv_comp_of_eq (hG.mdifferentiableAt (by simp)) hdc hc0
    rw [show (fun s => D.dbl FL hFL m ((F₁ ∘ c) s) ((F₂ ∘ c) s)) = (fun x => D.dbl FL hFL m (F₁ x) (F₂ x)) ∘ c from rfl, this]
    show mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun x => D.dbl FL hFL m (F₁ x) (F₂ x)) (c 0) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) c 0 (1 : ℝ)) = _
    rw [hcd', hc0]
  rw [e1, e2, e3] at key
  simp only [Function.comp_apply] at key
  rw [hc0] at key
  exact key

end EngineAData
end EinsteinSmallDiameter.Construction.PrequantumCert
