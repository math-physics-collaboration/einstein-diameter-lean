import EinsteinSmallDiameter.Construction.PrequantumDoubleQAux4

/-!
# `dbl_induced'` and `dbl_swap'` (the two remaining manifold lemmas of the doubling, with the hypothesis `hm`)

Generic construction of a map `e` of the doubled bundle with `e (dbl p q) = dbl (Ψ₁ p q) (Ψ₂ p q)` (`dbl_map_exists`),
its smoothness (`dbl_map_smooth`, from local sections) and tangent-vector formula (`dbl_map_theta`), then the induced
diffeomorphism `dbl_induced'` and the swap `dbl_swap'`.
-/

open scoped ContDiff Manifold Topology

namespace EinsteinSmallDiameter.Construction.PrequantumCert

open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction

namespace EngineAData

theorem compat_rot (D : EngineAData) (t : ℝ) {p q : D.P} (h : D.compat p q) :
    D.compat (D.rot t p) (D.rot t q) := by
  unfold compat at *
  rw [D.proj_rot, D.proj_rot]; exact h

/-- A map `e` of the doubled bundle with `e (dbl p q) = dbl (Ψ₁ p q) (Ψ₂ p q)` exists as soon as `Ψ` preserves
compatibility and commutes with the diagonal rotation up to a common rotation. -/
theorem dbl_map_exists (D : EngineAData) (hF2 : FormEquivariant D.F) (FL : Form2) (hFL : FL = (2 : ℝ) • D.F)
    (m : ℕ) (hm : toE6 (sigma D.o) ∈ Metric.ball (D.b m) (D.r m)) (Ψ₁ Ψ₂ : D.P → D.P → D.P)
    (hcΨ : ∀ p q, D.compat p q → D.compat (Ψ₁ p q) (Ψ₂ p q))
    (hrΨ : ∀ p q, D.compat p q → ∀ t : ℝ, ∃ t' : ℝ,
      Ψ₁ (D.rot t p) (D.rot t q) = D.rot t' (Ψ₁ p q) ∧ Ψ₂ (D.rot t p) (D.rot t q) = D.rot t' (Ψ₂ p q)) :
    ∃ e : (D.dblD FL hFL).P → (D.dblD FL hFL).P,
      ∀ p q, D.compat p q → e (D.dbl FL hFL m p q) = D.dbl FL hFL m (Ψ₁ p q) (Ψ₂ p q) := by
  classical
  let e : (D.dblD FL hFL).P → (D.dblD FL hFL).P := fun x =>
    if h : ∃ p q, D.compat p q ∧ D.dbl FL hFL m p q = x then
      D.dbl FL hFL m (Ψ₁ h.choose h.choose_spec.choose) (Ψ₂ h.choose h.choose_spec.choose) else x
  refine ⟨e, fun p q hc => ?_⟩
  have key : ∀ p' q', D.compat p' q' → D.dbl FL hFL m p' q' = D.dbl FL hFL m p q →
      D.dbl FL hFL m (Ψ₁ p' q') (Ψ₂ p' q') = D.dbl FL hFL m (Ψ₁ p q) (Ψ₂ p q) := by
    intro p' q' hc' he'
    obtain ⟨t, h1, h2⟩ := (D.dbl_eq' hF2 FL hFL m hm p' q' p q hc' hc).1 he'
    obtain ⟨t', k1, k2⟩ := hrΨ p' q' hc' t
    rw [h1, h2, k1, k2]
    exact ((D.dbl_eq' hF2 FL hFL m hm _ _ _ _ (hcΨ p' q' hc') (compat_rot D t' (hcΨ p' q' hc'))).2
      ⟨t', rfl, rfl⟩)
  have hex : ∃ p' q', D.compat p' q' ∧ D.dbl FL hFL m p' q' = D.dbl FL hFL m p q := ⟨p, q, hc, rfl⟩
  simp only [e, dif_pos hex]
  exact key _ _ hex.choose_spec.choose_spec.1 hex.choose_spec.choose_spec.2

/-- Smoothness of such a map. -/
theorem dbl_map_smooth (D : EngineAData) (hF2 : FormEquivariant D.F) (FL : Form2) (hFL : FL = (2 : ℝ) • D.F)
    (m : ℕ) (hm : toE6 (sigma D.o) ∈ Metric.ball (D.b m) (D.r m)) (Ψ₁ Ψ₂ : D.P → D.P → D.P)
    (hcΨ : ∀ p q, D.compat p q → D.compat (Ψ₁ p q) (Ψ₂ p q))
    (hsm : ∀ (F₁ F₂ : (D.dblD FL hFL).P → D.P) (x₀ : (D.dblD FL hFL).P),
      ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ F₁ x₀ → ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ F₂ x₀ →
      ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (fun x => Ψ₁ (F₁ x) (F₂ x)) x₀ ∧
      ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (fun x => Ψ₂ (F₁ x) (F₂ x)) x₀)
    (e : (D.dblD FL hFL).P → (D.dblD FL hFL).P)
    (he : ∀ p q, D.compat p q → e (D.dbl FL hFL m p q) = D.dbl FL hFL m (Ψ₁ p q) (Ψ₂ p q)) :
    ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ e := by
  intro x₀
  obtain ⟨F₁, F₂, h1, h2, hev⟩ := D.dbl_section hF2 FL hFL m hm x₀
  obtain ⟨k1, k2⟩ := hsm F₁ F₂ x₀ h1 h2
  have hs := D.dbl_smooth_at hF2 FL hFL m hm (fun x => Ψ₁ (F₁ x) (F₂ x)) (fun x => Ψ₂ (F₁ x) (F₂ x)) x₀ k1 k2
    (hev.mono fun x hx => hcΨ _ _ hx.1)
  refine hs.congr_of_eventuallyEq ?_
  filter_upwards [hev] with x hx
  rw [← he _ _ hx.1, hx.2]

/-- Tangent-vector formula for such a map, in terms of local sections. -/
theorem dbl_map_theta (D : EngineAData) (hF2 : FormEquivariant D.F) (FL : Form2) (hFL : FL = (2 : ℝ) • D.F)
    (m : ℕ) (hm : toE6 (sigma D.o) ∈ Metric.ball (D.b m) (D.r m)) (Ψ₁ Ψ₂ : D.P → D.P → D.P)
    (hcΨ : ∀ p q, D.compat p q → D.compat (Ψ₁ p q) (Ψ₂ p q))
    (hsm : ∀ (F₁ F₂ : (D.dblD FL hFL).P → D.P) (x₀ : (D.dblD FL hFL).P),
      ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ F₁ x₀ → ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ F₂ x₀ →
      ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (fun x => Ψ₁ (F₁ x) (F₂ x)) x₀ ∧
      ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (fun x => Ψ₂ (F₁ x) (F₂ x)) x₀)
    (e : (D.dblD FL hFL).P → (D.dblD FL hFL).P)
    (he : ∀ p q, D.compat p q → e (D.dbl FL hFL m p q) = D.dbl FL hFL m (Ψ₁ p q) (Ψ₂ p q))
    (x₀ : (D.dblD FL hFL).P) (v : E7) :
    ∃ F₁ F₂ : (D.dblD FL hFL).P → D.P, ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ F₁ x₀ ∧
      ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ F₂ x₀ ∧
      (D.dblD FL hFL).θ.val x₀ ![v] =
        D.θ.val (F₁ x₀) ![mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) F₁ x₀ v] -
          D.θ.val (F₂ x₀) ![mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) F₂ x₀ v] ∧
      (D.dblD FL hFL).θ.val (e x₀) ![mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) e x₀ v] =
        D.θ.val (Ψ₁ (F₁ x₀) (F₂ x₀)) ![mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun x => Ψ₁ (F₁ x) (F₂ x)) x₀ v] -
          D.θ.val (Ψ₂ (F₁ x₀) (F₂ x₀)) ![mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun x => Ψ₂ (F₁ x) (F₂ x)) x₀ v] := by
  obtain ⟨F₁, F₂, h1, h2, hev⟩ := D.dbl_section hF2 FL hFL m hm x₀
  obtain ⟨k1, k2⟩ := hsm F₁ F₂ x₀ h1 h2
  refine ⟨F₁, F₂, h1, h2, ?_, ?_⟩
  · have hv := D.dbl_theta_vec hF2 FL hFL m hm F₁ F₂ x₀ h1 h2 (hev.mono fun x hx => hx.1) v
    have hG : (fun x => D.dbl FL hFL m (F₁ x) (F₂ x)) =ᶠ[𝓝 x₀] id := hev.mono fun x hx => hx.2
    rw [hG.mfderiv_eq, mfderiv_id] at hv
    rw [hev.self_of_nhds.2] at hv
    exact hv
  · have hv := D.dbl_theta_vec hF2 FL hFL m hm (fun x => Ψ₁ (F₁ x) (F₂ x)) (fun x => Ψ₂ (F₁ x) (F₂ x)) x₀ k1 k2
      (hev.mono fun x hx => hcΨ _ _ hx.1) v
    have hG : e =ᶠ[𝓝 x₀] (fun x => D.dbl FL hFL m (Ψ₁ (F₁ x) (F₂ x)) (Ψ₂ (F₁ x) (F₂ x))) := by
      filter_upwards [hev] with x hx
      rw [← he _ _ hx.1, hx.2]
    rw [hG.mfderiv_eq, hG.self_of_nhds]
    exact hv


/-- Inverse maps preserve compatibility, when the forward maps cover base permutations and preserve it. -/
theorem dq_compat_inv (D : EngineAData) (a b : TotDiff D.datum)
    (ha : ∃ h : Equiv.Perm HcircOpens, ∀ p, D.proj (a p) = h (D.proj p))
    (hb : ∃ h : Equiv.Perm HcircOpens, ∀ p, D.proj (b p) = h (D.proj p))
    (hab : ∀ p q, D.compat p q → D.compat (a p) (b q)) :
    ∀ p q, D.compat p q → D.compat (a.symm p) (b.symm q) := by
  obtain ⟨ha_h, hap0⟩ := ha
  obtain ⟨hb_h, hbp0⟩ := hb
  have hap : ∀ p : D.P, D.proj (a p) = ha_h (D.proj p) := fun p => hap0 p
  have hbp : ∀ p : D.P, D.proj (b p) = hb_h (D.proj p) := fun p => hbp0 p
  have key : ∀ y : HcircOpens, ((hb_h ⟨sigma y.1, dq_sigma_mem y.2⟩ : HcircOpens) : H) =
      sigma ((ha_h y : HcircOpens) : H) := by
    intro y
    obtain ⟨p₁, hp₁⟩ := D.proj_surjective y
    obtain ⟨q₁, hq₁⟩ := D.proj_surjective (⟨sigma y.1, dq_sigma_mem y.2⟩ : HcircOpens)
    have hc : D.compat p₁ q₁ := by
      show ((D.proj q₁ : HcircOpens) : H) = sigma ((D.proj p₁ : HcircOpens) : H)
      rw [hq₁, hp₁]
    have := hab p₁ q₁ hc
    unfold compat at this
    rw [hap, hbp, hp₁, hq₁] at this
    exact this
  intro p q hc
  have h1 : D.proj q = hb_h (D.proj (b.symm q)) :=
    (congrArg D.proj (b.apply_symm_apply q)).symm.trans (hbp (b.symm q))
  have h2 : D.proj p = ha_h (D.proj (a.symm p)) :=
    (congrArg D.proj (a.apply_symm_apply p)).symm.trans (hap (a.symm p))
  unfold compat at hc ⊢
  rw [h1, h2] at hc
  have h3 : hb_h (D.proj (b.symm q)) = hb_h ⟨sigma (D.proj (a.symm p)).1, dq_sigma_mem (D.proj (a.symm p)).2⟩ :=
    Subtype.ext (hc.trans (key _).symm)
  have h4 := hb_h.injective h3
  rw [h4]


/-- A smooth map multiplying `θ` by `c` on tangent vectors pulls `θ` back to `c • θ`. -/
theorem dq_pullback_of_vec (E : EngineAData) (φ : E.P → E.P) (hφ : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ φ) (c : ℝ)
    (h : ∀ (x : E.P) (v : E7), E.θ.val (φ x) ![mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) φ x v] = c * E.θ.val x ![v]) :
    TauCeti.SmoothForm.mpullback φ hφ E.θ = c • E.θ := by
  apply Subtype.ext
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0] := by ext i; fin_cases i; rfl
  have h1 := TauCeti.SmoothForm.mpullback_apply_one φ hφ E.θ x (v 0)
  have h2 := h x (v 0)
  rw [hv]
  refine h1.trans (h2.trans ?_)
  rfl


theorem dbl_induced' (D : EngineAData) (hF2 : FormEquivariant D.F) (FL : Form2) (hFL : FL = (2 : ℝ) • D.F)
    (m : ℕ) (hm : toE6 (sigma D.o) ∈ Metric.ball (D.b m) (D.r m))
    (a b : TotDiff D.datum) (ha : a ∈ ThetaLifts D.datum) (hb : b ∈ ThetaLifts D.datum)
    (hab : ∀ p q, D.compat p q → D.compat (a p) (b q)) :
    ∃ e : TotDiff (D.dblD FL hFL).datum, e ∈ ThetaLifts (D.dblD FL hFL).datum ∧
      ∀ p q, D.compat p q → e (D.dbl FL hFL m p q) = D.dbl FL hFL m (a p) (b q) := by
  have haP := ha.2.2
  have hbP := hb.2.2
  obtain ⟨haθ, har, haP'⟩ := ha
  obtain ⟨hbθ, hbr, hbP'⟩ := hb
  have haθ' := TauCeti.SmoothForm.mem_diffeomorphStabilizer.1 haθ
  have hbθ' := TauCeti.SmoothForm.mem_diffeomorphStabilizer.1 hbθ
  have hθa : ∀ (p : D.P) (w : E7), D.θ.val (a p) ![mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) a p w] = D.θ.val p ![w] := by
    intro p w
    have h := TauCeti.SmoothForm.mpullback_apply_one a a.contMDiff D.datum.θ p w
    rw [haθ'] at h
    exact h.symm
  have hθb : ∀ (p : D.P) (w : E7), D.θ.val (b p) ![mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) b p w] = D.θ.val p ![w] := by
    intro p w
    have h := TauCeti.SmoothForm.mpullback_apply_one b b.contMDiff D.datum.θ p w
    rw [hbθ'] at h
    exact h.symm
  have har' : ∀ t (p : D.P), a (D.rot t p) = D.rot t (a p) := fun t p => har t p
  have hbr' : ∀ t (p : D.P), b (D.rot t p) = D.rot t (b p) := fun t p => hbr t p
  have har_s : ∀ t (p : D.P), a.symm (D.rot t p) = D.rot t (a.symm p) := fun t p => a.injective (by
    have h1 : a (a.symm (D.rot t p)) = D.rot t p := a.apply_symm_apply _
    have h2 : a (D.rot t (a.symm p)) = D.rot t p := (har' t _).trans (congrArg (D.rot t) (a.apply_symm_apply p))
    exact h1.trans h2.symm)
  have hbr_s : ∀ t (p : D.P), b.symm (D.rot t p) = D.rot t (b.symm p) := fun t p => b.injective (by
    have h1 : b (b.symm (D.rot t p)) = D.rot t p := b.apply_symm_apply _
    have h2 : b (D.rot t (b.symm p)) = D.rot t p := (hbr' t _).trans (congrArg (D.rot t) (b.apply_symm_apply p))
    exact h1.trans h2.symm)
  have hab' := dq_compat_inv D a b haP hbP hab
  obtain ⟨e, he⟩ := D.dbl_map_exists hF2 FL hFL m hm (fun p _ => a p) (fun _ q => b q)
    (fun p q hc => hab p q hc) (fun p q _ t => ⟨t, har' t p, hbr' t q⟩)
  obtain ⟨e', he'⟩ := D.dbl_map_exists hF2 FL hFL m hm (fun p _ => a.symm p) (fun _ q => b.symm q)
    (fun p q hc => hab' p q hc) (fun p q _ t => ⟨t, har_s t p, hbr_s t q⟩)
  have hes := D.dbl_map_smooth hF2 FL hFL m hm (fun p _ => a p) (fun _ q => b q) (fun p q hc => hab p q hc)
    (fun F₁ F₂ x₀ h1 h2 => ⟨a.contMDiff.contMDiffAt.comp x₀ h1, b.contMDiff.contMDiffAt.comp x₀ h2⟩) e he
  have hes' := D.dbl_map_smooth hF2 FL hFL m hm (fun p _ => a.symm p) (fun _ q => b.symm q)
    (fun p q hc => hab' p q hc)
    (fun F₁ F₂ x₀ h1 h2 => ⟨a.symm.contMDiff.contMDiffAt.comp x₀ h1, b.symm.contMDiff.contMDiffAt.comp x₀ h2⟩) e' he'
  let E : TotDiff (D.dblD FL hFL).datum :=
    { toEquiv :=
        { toFun := e
          invFun := e'
          left_inv := fun x => by
            obtain ⟨p, q, hc, rfl⟩ := D.dbl_surj' hF2 FL hFL m hm x
            show e' (e _) = _
            rw [he p q hc, he' _ _ (hab p q hc)]
            exact congrArg₂ (D.dbl FL hFL m) (a.symm_apply_apply p) (b.symm_apply_apply q)
          right_inv := fun x => by
            obtain ⟨p, q, hc, rfl⟩ := D.dbl_surj' hF2 FL hFL m hm x
            show e (e' _) = _
            rw [he' p q hc, he _ _ (hab' p q hc)]
            exact congrArg₂ (D.dbl FL hFL m) (a.apply_symm_apply p) (b.apply_symm_apply q) }
      contMDiff_toFun := hes
      contMDiff_invFun := hes' }
  have hE : ∀ x, E x = e x := fun x => rfl
  refine ⟨E, ⟨?_, ?_, ?_⟩, fun p q hc => he p q hc⟩
  · rw [TauCeti.SmoothForm.mem_diffeomorphStabilizer]
    have hsm : ∀ (F₁ F₂ : (D.dblD FL hFL).P → D.P) (x₀ : (D.dblD FL hFL).P),
        ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ F₁ x₀ → ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ F₂ x₀ →
        ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (fun x => (fun p _ => a p) (F₁ x) (F₂ x)) x₀ ∧
        ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (fun x => (fun _ q => b q) (F₁ x) (F₂ x)) x₀ :=
      fun F₁ F₂ x₀ h1 h2 => ⟨a.contMDiff.contMDiffAt.comp x₀ h1, b.contMDiff.contMDiffAt.comp x₀ h2⟩
    have := (D.dblD FL hFL).dq_pullback_of_vec (⇑E) E.contMDiff 1 (fun x v => by
      obtain ⟨F₁, F₂, h1, h2, k1, k2⟩ := D.dbl_map_theta hF2 FL hFL m hm (fun p _ => a p) (fun _ q => b q)
        (fun p q hc => hab p q hc) hsm e he x v
      show (D.dblD FL hFL).θ.val (e x) ![mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) e x v] = 1 * _
      rw [one_mul, k2, k1]
      have c1 : mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun y => a (F₁ y)) x v =
          mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) a (F₁ x) (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) F₁ x v) := by
        have := mfderiv_comp x (a.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
          (h1.mdifferentiableAt (by simp))
        exact DFunLike.congr_fun this v
      have c2 : mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun y => b (F₂ y)) x v =
          mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) b (F₂ x) (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) F₂ x v) := by
        have := mfderiv_comp x (b.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
          (h2.mdifferentiableAt (by simp))
        exact DFunLike.congr_fun this v
      show D.θ.val (a (F₁ x)) ![mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun y => a (F₁ y)) x v] -
        D.θ.val (b (F₂ x)) ![mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun y => b (F₂ y)) x v] = _
      rw [c1, c2]
      exact congrArg₂ (fun u w => u - w) (hθa _ _) (hθb _ _))
    rw [one_smul] at this
    exact this
  · intro t x
    obtain ⟨p, q, hc, rfl⟩ := D.dbl_surj' hF2 FL hFL m hm x
    have hcr : D.compat (D.rot t p) q := by
      unfold compat at *
      rw [D.proj_rot]; exact hc
    show e ((D.dblD FL hFL).rot t (D.dbl FL hFL m p q)) = (D.dblD FL hFL).rot t (e (D.dbl FL hFL m p q))
    rw [D.dbl_rot' hF2 FL hFL m hm t p q hc, he _ _ hcr, he p q hc,
      D.dbl_rot' hF2 FL hFL m hm t (a p) (b q) (hab p q hc), har' t p]
  · obtain ⟨h, hh⟩ := haP'
    refine ⟨h, fun x => ?_⟩
    obtain ⟨p, q, hc, rfl⟩ := D.dbl_surj' hF2 FL hFL m hm x
    show (D.dblD FL hFL).proj (e (D.dbl FL hFL m p q)) = h ((D.dblD FL hFL).proj (D.dbl FL hFL m p q))
    rw [he p q hc, D.dbl_proj' hF2 FL hFL m hm _ _ (hab p q hc), D.dbl_proj' hF2 FL hFL m hm p q hc]
    exact hh p


theorem compat_symm (D : EngineAData) {p q : D.P} (h : D.compat p q) : D.compat q p := by
  unfold compat at *
  rw [h, DblCore.sigma_sigma_apply]

theorem dbl_swap' (D : EngineAData) (hF2 : FormEquivariant D.F) (FL : Form2) (hFL : FL = (2 : ℝ) • D.F)
    (m : ℕ) (hm : toE6 (sigma D.o) ∈ Metric.ball (D.b m) (D.r m)) :
    ∃ s : TotDiff (D.dblD FL hFL).datum,
      (∀ t x, s ((D.dblD FL hFL).rot t x) = (D.dblD FL hFL).rot (-t) (s x)) ∧
      TauCeti.SmoothForm.mpullback s s.contMDiff (D.dblD FL hFL).θ = ((-1 : ℝ)) • (D.dblD FL hFL).θ ∧
      ∀ p q, D.compat p q → s (D.dbl FL hFL m p q) = D.dbl FL hFL m q p := by
  obtain ⟨e, he⟩ := D.dbl_map_exists hF2 FL hFL m hm (fun _ q => q) (fun p _ => p)
    (fun p q hc => D.compat_symm hc) (fun p q _ t => ⟨t, rfl, rfl⟩)
  have hsm : ∀ (F₁ F₂ : (D.dblD FL hFL).P → D.P) (x₀ : (D.dblD FL hFL).P),
      ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ F₁ x₀ → ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ F₂ x₀ →
      ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (fun x => (fun _ q => q) (F₁ x) (F₂ x)) x₀ ∧
      ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (fun x => (fun p _ => p) (F₁ x) (F₂ x)) x₀ :=
    fun F₁ F₂ x₀ h1 h2 => ⟨h2, h1⟩
  have hes := D.dbl_map_smooth hF2 FL hFL m hm (fun _ q => q) (fun p _ => p)
    (fun p q hc => D.compat_symm hc) hsm e he
  have hinv : ∀ x, e (e x) = x := fun x => by
    obtain ⟨p, q, hc, rfl⟩ := D.dbl_surj' hF2 FL hFL m hm x
    rw [he p q hc]
    exact he q p (D.compat_symm hc)
  let S : TotDiff (D.dblD FL hFL).datum :=
    { toEquiv := { toFun := e, invFun := e, left_inv := hinv, right_inv := hinv }
      contMDiff_toFun := hes
      contMDiff_invFun := hes }
  refine ⟨S, ?_, ?_, fun p q hc => he p q hc⟩
  · intro t x
    obtain ⟨p, q, hc, rfl⟩ := D.dbl_surj' hF2 FL hFL m hm x
    have hcr : D.compat (D.rot t p) q := by
      unfold compat at *
      rw [D.proj_rot]; exact hc
    show e ((D.dblD FL hFL).rot t (D.dbl FL hFL m p q)) = (D.dblD FL hFL).rot (-t) (e (D.dbl FL hFL m p q))
    rw [D.dbl_rot' hF2 FL hFL m hm t p q hc, he _ _ hcr, he p q hc,
      D.dbl_rot' hF2 FL hFL m hm (-t) q p (D.compat_symm hc)]
    have hs := D.compat_symm hc
    have hcr2 : D.compat (D.rot (-t) q) p := by
      unfold compat at *
      rw [D.proj_rot]; exact hs
    exact (D.dbl_eq' hF2 FL hFL m hm q (D.rot t p) (D.rot (-t) q) p (D.compat_symm hcr) hcr2).2
      ⟨-t, rfl, by rw [← D.rot_add, neg_add_cancel, D.rot_zero]⟩
  · have := (D.dblD FL hFL).dq_pullback_of_vec (⇑S) S.contMDiff (-1) (fun x v => by
      obtain ⟨F₁, F₂, h1, h2, k1, k2⟩ := D.dbl_map_theta hF2 FL hFL m hm (fun _ q => q) (fun p _ => p)
        (fun p q hc => D.compat_symm hc) hsm e he x v
      show (D.dblD FL hFL).θ.val (e x) ![mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) e x v] = -1 * _
      rw [k2, k1]
      show D.θ.val (F₂ x) ![mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) F₂ x v] -
        D.θ.val (F₁ x) ![mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) F₁ x v] = _
      ring)
    exact this

end EngineAData
end EinsteinSmallDiameter.Construction.PrequantumCert
