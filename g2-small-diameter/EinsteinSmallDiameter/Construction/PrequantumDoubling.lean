import EinsteinSmallDiameter.Construction.PrequantumEngine
import EinsteinSmallDiameter.Construction.Complement
import EinsteinSmallDiameter.Nil.Fixed

/-!
# Doubling: the structure `DoubledBulk` and formal assembly

The equations `dbl_rot`, `dbl_sigma`, `dbl_pi` of `DoubledBulk` are required only for compatible pairs `(p, q)` (with
`q` over `σ(proj p)`): for pairs with `q` not over `σ(proj p)`, `q = p` already contradicts the freeness of `σ` on `H°`.
`DblCore` packages the geometric input (the fibre product modulo the diagonal circle, a
bundle `L` for the trivial group, with the diffeomorphisms `ℓ π`, `s`); `doubledBulk_of_core` is the formal assembly
of the `Π̂`-datum (`Π̂ = Π ⋊ ⟨σ⟩`).
-/

open scoped ContDiff Manifold Matrix

namespace EinsteinSmallDiameter.Construction.PrequantumCert

open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction

/-- `q` lies over `σ (proj p)`. -/
def DblCompat {gs : ℝ} {half : Form2}
    (D₂ : EqPrequantumDatum 𝓘(ℝ, E6) HcircOpens half Pi actPi 1 gs 𝓘(ℝ, E7)) (p q : D₂.P) : Prop :=
  D₂.proj q = actPihat sigmaHat (D₂.proj p)

/-- **The doubled bulk bundle**: `D₂` a `Π`-datum for `F/2 − δ`, `D` the `Π̂`-datum for `F − 2δ`,
`dbl (p, q) = [p, q]` for compatible pairs; `dbl_rot`, `dbl_sigma`, `dbl_pi` hold for compatible pairs only. -/
structure DoubledBulk (P : Params) (half F' : Form2) where
  D₂ : EqPrequantumDatum 𝓘(ℝ, E6) HcircOpens half Pi actPi 1 P.gs 𝓘(ℝ, E7)
  D : EqPrequantumDatum 𝓘(ℝ, E6) HcircOpens F' Pihat actPihat wPihat P.gs 𝓘(ℝ, E7)
  dbl : D₂.P → D₂.P → D.P
  dbl_proj : ∀ p q, DblCompat D₂ p q → D.proj (dbl p q) = D₂.proj p
  dbl_surj : ∀ x, ∃ p q, DblCompat D₂ p q ∧ dbl p q = x
  dbl_eq : ∀ p q p' q', DblCompat D₂ p q → DblCompat D₂ p' q' →
    (dbl p q = dbl p' q' ↔ ∃ t, p' = D₂.rot t p ∧ q' = D₂.rot t q)
  dbl_rot : ∀ t p q, DblCompat D₂ p q → D.rot t (dbl p q) = dbl (D₂.rot t p) q
  dbl_sigma : ∀ p q, DblCompat D₂ p q → D.lift sigmaHat (dbl p q) = dbl q p
  dbl_pi : ∀ (π : Pi) p q, DblCompat D₂ p q →
    D.lift (piHat π) (dbl p q) = dbl (D₂.lift π p) (D₂.lift (sigmaConj π) q)
  /-- **Connection identity** `dbl^*θ_L = pr₁^*θ₂ − pr₂^*θ₂`, stated along smooth curves of compatible pairs (the
  fibre product carries no manifold structure here): `t ↦ dbl (γ₁ t) (γ₂ t)` is smooth and its `θ_L`-velocity is the
  difference of the `θ₂`-velocities. -/
  dbl_theta : ∀ γ₁ γ₂ : ℝ → D₂.P, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) ∞ γ₁ → ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) ∞ γ₂ →
    (∀ t, DblCompat D₂ (γ₁ t) (γ₂ t)) →
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) ∞ (fun t => dbl (γ₁ t) (γ₂ t)) ∧
    ∀ t, D.θ.val (dbl (γ₁ t) (γ₂ t)) ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) (fun t => dbl (γ₁ t) (γ₂ t)) t (1 : ℝ)] =
      D₂.θ.val (γ₁ t) ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) γ₁ t (1 : ℝ)] -
        D₂.θ.val (γ₂ t) ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) γ₂ t (1 : ℝ)]


theorem sigmaHat_sq : sigmaHat * sigmaHat = 1 := Subtype.ext (lem_free_sigma.1)

/-- `σ̂` is an involution on `H°`. -/
theorem actSigma_invol (y : HcircOpens) : actPihat sigmaHat (actPihat sigmaHat y) = y := by
  rw [← Equiv.Perm.mul_apply, ← map_mul, sigmaHat_sq, map_one]; rfl

theorem DblCompat.symm {gs : ℝ} {half : Form2}
    {D₂ : EqPrequantumDatum 𝓘(ℝ, E6) HcircOpens half Pi actPi 1 gs 𝓘(ℝ, E7)} {p q : D₂.P}
    (h : DblCompat D₂ p q) : DblCompat D₂ q p := by
  unfold DblCompat at *
  rw [h, actSigma_invol]

theorem actPi_conj (π : Pi) (y : HcircOpens) :
    actPi (sigmaConj π) (actPihat sigmaHat y) = actPihat sigmaHat (actPi π y) := by
  have : piHat (sigmaConj π) = sigmaHat * piHat π * sigmaHat⁻¹ := by
    apply Subtype.ext
    simp [piHat, sigmaConj, sigmaHat, sigma_inv]
  show actPihat (piHat (sigmaConj π)) _ = actPihat sigmaHat (actPihat (piHat π) y)
  rw [this]
  have hs : sigmaHat⁻¹ = sigmaHat := inv_eq_of_mul_eq_one_right sigmaHat_sq
  rw [hs]
  simp only [map_mul, Equiv.Perm.mul_apply]
  rw [actSigma_invol]

theorem DblCompat.lift {gs : ℝ} {half : Form2}
    {D₂ : EqPrequantumDatum 𝓘(ℝ, E6) HcircOpens half Pi actPi 1 gs 𝓘(ℝ, E7)} {p q : D₂.P}
    (h : DblCompat D₂ p q) (π : Pi) : DblCompat D₂ (D₂.lift π p) (D₂.lift (sigmaConj π) q) := by
  unfold DblCompat at *
  rw [D₂.proj_lift, D₂.proj_lift, h, actPi_conj]


/-- **Geometric input of the doubling**: the bundle `L = (P₂ ×_σ P₂)/U(1)` for the trivial group (curvature `F'`), the
doubling map `dbl`, the diffeomorphisms `ell π` (`π̂[p,q] = [π̂p,(σπσ)^q]`) and the swap `s` (`σ̂[p,q] = [q,p]`). -/
structure DblCore {gs : ℝ} {half F' : Form2}
    (D₂ : EqPrequantumDatum 𝓘(ℝ, E6) HcircOpens half Pi actPi 1 gs 𝓘(ℝ, E7)) (L : TrivDatum gs F') where
  dbl : D₂.P → D₂.P → L.P
  ell : Pi → TotDiff L
  s : TotDiff L
  dbl_proj : ∀ p q, DblCompat D₂ p q → L.proj (dbl p q) = D₂.proj p
  dbl_surj : ∀ x, ∃ p q, DblCompat D₂ p q ∧ dbl p q = x
  dbl_eq : ∀ p q p' q', DblCompat D₂ p q → DblCompat D₂ p' q' →
    (dbl p q = dbl p' q' ↔ ∃ t, p' = D₂.rot t p ∧ q' = D₂.rot t q)
  dbl_rot : ∀ t p q, DblCompat D₂ p q → L.rot t (dbl p q) = dbl (D₂.rot t p) q
  ell_dbl : ∀ (π : Pi) p q, DblCompat D₂ p q →
    ell π (dbl p q) = dbl (D₂.lift π p) (D₂.lift (sigmaConj π) q)
  s_dbl : ∀ p q, DblCompat D₂ p q → s (dbl p q) = dbl q p
  ell_mem : ∀ π, ell π ∈ ThetaLifts L
  s_rot : ∀ t x, s (L.rot t x) = L.rot (-t) (s x)
  s_theta : TauCeti.SmoothForm.mpullback s s.contMDiff L.θ = ((-1 : ℝ)) • L.θ
  /-- **Connection identity** `dbl^*θ_L = pr₁^*θ₂ − pr₂^*θ₂`, stated along smooth curves of compatible pairs (the
  fibre product carries no manifold structure here): `t ↦ dbl (γ₁ t) (γ₂ t)` is smooth and its `θ_L`-velocity is the
  difference of the `θ₂`-velocities. -/
  dbl_theta : ∀ γ₁ γ₂ : ℝ → D₂.P, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) ∞ γ₁ → ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) ∞ γ₂ →
    (∀ t, DblCompat D₂ (γ₁ t) (γ₂ t)) →
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) ∞ (fun t => dbl (γ₁ t) (γ₂ t)) ∧
    ∀ t, L.θ.val (dbl (γ₁ t) (γ₂ t)) ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) (fun t => dbl (γ₁ t) (γ₂ t)) t (1 : ℝ)] =
      D₂.θ.val (γ₁ t) ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) γ₁ t (1 : ℝ)] -
        D₂.θ.val (γ₂ t) ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) γ₂ t (1 : ℝ)]

namespace DblCore

variable {gs : ℝ} {half F' : Form2}
  {D₂ : EqPrequantumDatum 𝓘(ℝ, E6) HcircOpens half Pi actPi 1 gs 𝓘(ℝ, E7)} {L : TrivDatum gs F'}
  (C : DblCore D₂ L)

theorem ext_dbl {a b : TotDiff L} (h : ∀ p q, DblCompat D₂ p q → a (C.dbl p q) = b (C.dbl p q)) : a = b := by
  ext x
  obtain ⟨p, q, hc, rfl⟩ := C.dbl_surj x
  exact h p q hc

theorem ell_proj (π : Pi) (x : L.P) : L.proj (C.ell π x) = actPi π (L.proj x) := by
  obtain ⟨p, q, hc, rfl⟩ := C.dbl_surj x
  rw [C.ell_dbl π p q hc, C.dbl_proj _ _ (hc.lift π), C.dbl_proj _ _ hc, D₂.proj_lift]

theorem s_proj (x : L.P) : L.proj (C.s x) = actPihat sigmaHat (L.proj x) := by
  obtain ⟨p, q, hc, rfl⟩ := C.dbl_surj x
  rw [C.s_dbl p q hc, C.dbl_proj _ _ hc.symm, C.dbl_proj _ _ hc]
  exact hc

theorem sigmaConj_mul (a b : Pi) : sigmaConj (a * b) = sigmaConj a * sigmaConj b := by
  apply Subtype.ext
  simp [sigmaConj, mul_assoc]

theorem sigmaConj_one : sigmaConj (1 : Pi) = 1 := by
  apply Subtype.ext
  simp [sigmaConj]

theorem sigmaConj_sigmaConj (a : Pi) : sigmaConj (sigmaConj a) = a := by
  apply Subtype.ext
  simp only [sigmaConj, sigma_inv]
  have := lem_free_sigma.1
  calc sigma * (sigma * a.1 * sigma) * sigma = (sigma * sigma) * a.1 * (sigma * sigma) := by group
    _ = a.1 := by rw [this]; simp

theorem ell_mul (a b : Pi) : C.ell (a * b) = C.ell a * C.ell b := by
  apply C.ext_dbl
  intro p q hc
  show C.ell (a * b) (C.dbl p q) = C.ell a (C.ell b (C.dbl p q))
  rw [C.ell_dbl _ _ _ hc, C.ell_dbl _ _ _ hc, C.ell_dbl _ _ _ (hc.lift b), D₂.lift_mul, sigmaConj_mul,
    D₂.lift_mul]

theorem ell_one : C.ell 1 = 1 := by
  apply C.ext_dbl
  intro p q hc
  show C.ell 1 (C.dbl p q) = C.dbl p q
  rw [C.ell_dbl _ _ _ hc, sigmaConj_one, D₂.lift_one, D₂.lift_one]

theorem s_s : C.s * C.s = 1 := by
  apply C.ext_dbl
  intro p q hc
  show C.s (C.s (C.dbl p q)) = C.dbl p q
  rw [C.s_dbl _ _ hc, C.s_dbl _ _ hc.symm]

theorem s_ell (a : Pi) : C.s * C.ell a * C.s = C.ell (sigmaConj a) := by
  apply C.ext_dbl
  intro p q hc
  show C.s (C.ell a (C.s (C.dbl p q))) = C.ell (sigmaConj a) (C.dbl p q)
  rw [C.s_dbl _ _ hc, C.ell_dbl _ _ _ hc.symm, C.s_dbl _ _ (hc.symm.lift a), C.ell_dbl _ _ _ hc,
    sigmaConj_sigmaConj]

theorem pihat_cases (g : Pihat) : g.1 ∈ Pi ∨ g.1 * sigma ∈ Pi := by
  by_cases h : g.1 ∈ Pi
  · exact Or.inl h
  · refine Or.inr ((mem_Pi_mul_iff g.2 sigmaHat.2).2 ?_)
    exact ⟨fun h' => absurd h' h, fun h' => absurd h' sigma_not_mem_Pi⟩

/-- The lift of `g ∈ Π̂`: `ℓ g` for `g ∈ Π`, and `ℓ (gσ) ∘ s` otherwise (`g = (gσ) σ`). -/
noncomputable def lift (g : Pihat) : TotDiff L :=
  open Classical in
  if h : g.1 ∈ Pi then C.ell ⟨g.1, h⟩ else C.ell ⟨g.1 * sigma, (pihat_cases g).resolve_left h⟩ * C.s

theorem lift_of_mem (g : Pihat) (h : g.1 ∈ Pi) : C.lift g = C.ell ⟨g.1, h⟩ := by
  simp [lift, h]

theorem lift_of_not_mem (g : Pihat) (h : g.1 ∉ Pi) :
    C.lift g = C.ell ⟨g.1 * sigma, (pihat_cases g).resolve_left h⟩ * C.s := by
  simp [lift, h]

theorem lift_one : C.lift 1 = 1 := by
  rw [C.lift_of_mem 1 (one_mem _)]
  exact C.ell_one

theorem lift_mul (g h : Pihat) : C.lift (g * h) = C.lift g * C.lift h := by
  have hs : sigma * sigma = 1 := lem_free_sigma.1
  have hmul := mem_Pi_mul_iff g.2 h.2
  have hgh : (g * h).1 = g.1 * h.1 := rfl
  by_cases hg : g.1 ∈ Pi <;> by_cases hh : h.1 ∈ Pi
  · have hgh' : (g * h).1 ∈ Pi := hgh ▸ hmul.2 ⟨fun _ => hh, fun _ => hg⟩
    rw [C.lift_of_mem _ hgh', C.lift_of_mem _ hg, C.lift_of_mem _ hh, ← C.ell_mul]
    rfl
  · have hgh' : (g * h).1 ∉ Pi := fun hx => hh ((hmul.1 (hgh ▸ hx)).1 hg |> fun h' => h') 
    rw [C.lift_of_not_mem _ hgh', C.lift_of_mem _ hg, C.lift_of_not_mem _ hh, ← mul_assoc, ← C.ell_mul]
    congr 2
  · have hgh' : (g * h).1 ∉ Pi := fun hx => hg ((hmul.1 (hgh ▸ hx)).2 hh)
    rw [C.lift_of_not_mem _ hgh', C.lift_of_not_mem _ hg, C.lift_of_mem _ hh]
    have e1 : (⟨(g * h).1 * sigma, (pihat_cases (g * h)).resolve_left hgh'⟩ : Pi) =
        ⟨g.1 * sigma, (pihat_cases g).resolve_left hg⟩ * sigmaConj ⟨h.1, hh⟩ := by
      apply Subtype.ext
      simp only [sigmaConj, sigma_inv, hgh, Subgroup.coe_mul]
      calc g.1 * h.1 * sigma = g.1 * (sigma * sigma) * h.1 * sigma := by rw [hs]; simp
        _ = _ := by simp only [mul_assoc]
    rw [e1, C.ell_mul, ← C.s_ell]
    simp only [mul_assoc, C.s_s, mul_one]
  · have hgh' : (g * h).1 ∈ Pi := hgh ▸ hmul.2 ⟨fun h' => absurd h' hg, fun h' => absurd h' hh⟩
    rw [C.lift_of_mem _ hgh', C.lift_of_not_mem _ hg, C.lift_of_not_mem _ hh]
    have e1 : (⟨(g * h).1, hgh'⟩ : Pi) =
        ⟨g.1 * sigma, (pihat_cases g).resolve_left hg⟩ * sigmaConj ⟨h.1 * sigma, (pihat_cases h).resolve_left hh⟩ := by
      apply Subtype.ext
      simp only [sigmaConj, sigma_inv, hgh, Subgroup.coe_mul]
      calc g.1 * h.1 = g.1 * (sigma * sigma) * h.1 * (sigma * sigma) := by rw [hs]; simp
        _ = _ := by simp only [mul_assoc]
    rw [e1, C.ell_mul, ← C.s_ell]
    simp only [mul_assoc]

theorem sigma_sigma_apply (y : H) : sigma (sigma y) = y := by
  have h := congrArg (fun f : Equiv.Perm H => f y) (lem_free_sigma.1)
  simpa using h

theorem lift_proj (g : Pihat) (x : L.P) : L.proj (C.lift g x) = actPihat g (L.proj x) := by
  by_cases h : g.1 ∈ Pi
  · rw [C.lift_of_mem g h, C.ell_proj]; rfl
  · rw [C.lift_of_not_mem g h]
    show L.proj (C.ell _ (C.s x)) = _
    rw [C.ell_proj, C.s_proj]
    apply Subtype.ext
    show (g.1 * sigma) (sigma (L.proj x).1) = g.1 (L.proj x).1
    rw [Equiv.Perm.mul_apply, sigma_sigma_apply]

theorem lift_rot (g : Pihat) (t : ℝ) (x : L.P) :
    C.lift g (L.rot t x) = L.rot (((wPihat g : ℤˣ) : ℤ) * t) (C.lift g x) := by
  by_cases h : g.1 ∈ Pi
  · have hw : wPihat g = 1 := by simp [wPihat, h]
    rw [C.lift_of_mem g h, hw]
    simpa using (C.ell_mem _).2.1 t x
  · have hw : wPihat g = -1 := by simp [wPihat, h]
    rw [C.lift_of_not_mem g h, hw]
    show C.ell _ (C.s (L.rot t x)) = _
    rw [C.s_rot, (C.ell_mem _).2.1]
    simp

theorem lift_theta (g : Pihat) :
    TauCeti.SmoothForm.mpullback (C.lift g) (C.lift g).contMDiff L.θ = (((wPihat g : ℤˣ) : ℤ) : ℝ) • L.θ := by
  by_cases h : g.1 ∈ Pi
  · have hw : wPihat g = 1 := by simp [wPihat, h]
    rw [hw]
    have := (C.ell_mem ⟨g.1, h⟩).1
    simpa [C.lift_of_mem g h] using this
  · have hw : wPihat g = -1 := by simp [wPihat, h]
    rw [hw]
    rw [C.lift_of_not_mem g h]
    have h1 := (C.ell_mem ⟨g.1 * sigma, (pihat_cases g).resolve_left h⟩).1
    have h2 := C.s_theta
    have : TauCeti.SmoothForm.mpullback ⇑(C.ell ⟨g.1 * sigma, (pihat_cases g).resolve_left h⟩ * C.s)
        (C.ell ⟨g.1 * sigma, (pihat_cases g).resolve_left h⟩ * C.s).contMDiff L.θ = ((-1 : ℝ)) • L.θ := by
      have h1' := TauCeti.SmoothForm.mem_diffeomorphStabilizer.1 h1
      have h3 := TauCeti.SmoothForm.mpullback_trans C.s (C.ell ⟨g.1 * sigma, (pihat_cases g).resolve_left h⟩) L.θ
      refine h3.trans ?_
      rw [h1']
      exact h2
    simpa using this

end DblCore

/-- **Formal assembly** of the doubled `Π̂`-datum from the geometric core. -/
noncomputable def doubledBulk_of_core (P : Params) {half F' : Form2}
    {D₂ : EqPrequantumDatum 𝓘(ℝ, E6) HcircOpens half Pi actPi 1 P.gs 𝓘(ℝ, E7)} {L : TrivDatum P.gs F'}
    (C : DblCore D₂ L) : DoubledBulk P half F' where
  D₂ := D₂
  D :=
    { P := L.P
      topologicalSpace := L.topologicalSpace
      chartedSpace := L.chartedSpace
      isManifold := L.isManifold
      t2Space := L.t2Space
      secondCountable := L.secondCountable
      proj := L.proj
      proj_smooth := L.proj_smooth
      proj_surjective := L.proj_surjective
      rot := L.rot
      rot_smooth_joint := L.rot_smooth_joint
      rot_smooth := L.rot_smooth
      rot_zero := L.rot_zero
      rot_add := L.rot_add
      rot_two_pi := L.rot_two_pi
      rot_free := L.rot_free
      proj_rot := L.proj_rot
      fibre_orbit := L.fibre_orbit
      local_section := L.local_section
      θ := L.θ
      θ_generator := L.θ_generator
      θ_rot := L.θ_rot
      dθ := L.dθ
      lift := fun g p => C.lift g p
      lift_smooth := fun g => (C.lift g).contMDiff
      lift_one := fun p => by rw [C.lift_one]; rfl
      lift_mul := fun g h p => by rw [C.lift_mul]; rfl
      proj_lift := fun g p => C.lift_proj g p
      lift_rot := fun g t p => C.lift_rot g t p
      lift_θ := fun g => C.lift_theta g }
  dbl := C.dbl
  dbl_proj := C.dbl_proj
  dbl_surj := C.dbl_surj
  dbl_eq := C.dbl_eq
  dbl_rot := C.dbl_rot
  dbl_sigma := fun p q hc => by
    show C.lift sigmaHat (C.dbl p q) = C.dbl q p
    have h : (sigmaHat : Pihat).1 ∉ Pi := sigma_not_mem_Pi
    rw [C.lift_of_not_mem _ h]
    have e : (⟨(sigmaHat : Pihat).1 * sigma, (DblCore.pihat_cases sigmaHat).resolve_left h⟩ : Pi) = 1 :=
      Subtype.ext lem_free_sigma.1
    rw [e, C.ell_one]
    show C.s (C.dbl p q) = _
    exact C.s_dbl p q hc
  dbl_pi := fun π p q hc => by
    show C.lift (piHat π) (C.dbl p q) = _
    rw [C.lift_of_mem _ π.2]
    exact C.ell_dbl π p q hc
  dbl_theta := C.dbl_theta

end EinsteinSmallDiameter.Construction.PrequantumCert
