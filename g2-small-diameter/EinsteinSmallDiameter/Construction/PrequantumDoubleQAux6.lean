import EinsteinSmallDiameter.Construction.PrequantumDoubleQAux5

/-!
# The doubling, existence form

`exists_doubled_core'` (exact statement of `exists_doubled_core`), which uses `dbl_induced'`, `dbl_swap'`, `dbl_theta'`
(with the hypothesis `hm`, which holds for the index `m` chosen in the proof) from `PrequantumDoubleQAux2/5.lean`. The
unprimed lemmas of `PrequantumDoubleQ.lean` have no `hm` and are not used.
-/

open scoped ContDiff Manifold Topology Matrix

namespace EinsteinSmallDiameter.Construction.PrequantumCert

open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction

/-- The lifts `φ g` of a von Dyck homomorphism through lifts of the generators are connection-preserving lifts of
`actPi g` (the argument of `datum_of_generator_lifts`). -/
theorem engineD_hS {gs : ℝ} {F' : Form2} (D : TrivDatum gs F') (f : Fin 8 → TotDiff D)
    (hf : ∀ i, f i ∈ ThetaLifts D) (hproj : ∀ i p, D.proj (f i p) = actPi (piGenSub i) (D.proj p))
    (φ : Pi →* TotDiff D) (hφ : ∀ i, φ (piGenSub i) = f i) (g : Pi) :
    φ g ∈ ThetaLifts D ∧ ∀ p, D.proj (φ g p) = actPi g (D.proj p) := by
  have hg : g ∈ Subgroup.closure (Set.range piGenSub) := by
    rw [piGen_closure_eq_top]; trivial
  let S : Subgroup Pi :=
    { carrier := {g | φ g ∈ ThetaLifts D ∧ ∀ p, D.proj (φ g p) = actPi g (D.proj p)}
      one_mem' := by
        refine ⟨by simpa using one_mem _, fun p => ?_⟩
        simp
      mul_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        refine ⟨by simpa using mul_mem ha hb, fun p => ?_⟩
        simp only [map_mul, Diffeomorph.coe_mul, Function.comp_apply]
        rw [ha', hb']
        rfl
      inv_mem' := by
        rintro a ⟨ha, ha'⟩
        refine ⟨by simpa using inv_mem ha, fun p => ?_⟩
        have h1 := ha' ((φ a)⁻¹ p)
        have h2 : φ a ((φ a)⁻¹ p) = p := by
          rw [← Diffeomorph.mul_apply, mul_inv_cancel]; rfl
        rw [map_inv]
        rw [h2] at h1
        rw [map_inv, Equiv.Perm.inv_def, Equiv.eq_symm_apply]
        exact h1.symm }
  have hle : Subgroup.closure (Set.range piGenSub) ≤ S := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨?_, ?_⟩
    · show φ (piGenSub i) ∈ _
      rw [hφ]; exact hf i
    · intro p
      show D.proj (φ (piGenSub i) p) = _
      rw [hφ]; exact hproj i p
  exact hle hg

/-- The `Π`-datum on a `TrivDatum` with lifts `φ` (as in `datum_of_generator_lifts`, kept as a definition so that its
total space, projection, action and connection are those of `D`). -/
noncomputable def engineD_D2 {gs : ℝ} {F' : Form2} (D : TrivDatum gs F') (φ : Pi →* TotDiff D)
    (hS : ∀ g : Pi, φ g ∈ ThetaLifts D ∧ ∀ p, D.proj (φ g p) = actPi g (D.proj p)) :
    EqPrequantumDatum 𝓘(ℝ, E6) HcircOpens F' Pi actPi 1 gs 𝓘(ℝ, E7) where
  P := D.P
  topologicalSpace := D.topologicalSpace
  chartedSpace := D.chartedSpace
  isManifold := D.isManifold
  t2Space := D.t2Space
  secondCountable := D.secondCountable
  proj := D.proj
  proj_smooth := D.proj_smooth
  proj_surjective := D.proj_surjective
  rot := D.rot
  rot_smooth_joint := D.rot_smooth_joint
  rot_smooth := D.rot_smooth
  rot_zero := D.rot_zero
  rot_add := D.rot_add
  rot_two_pi := D.rot_two_pi
  rot_free := D.rot_free
  proj_rot := D.proj_rot
  fibre_orbit := D.fibre_orbit
  local_section := D.local_section
  θ := D.θ
  θ_generator := D.θ_generator
  θ_rot := D.θ_rot
  dθ := D.dθ
  lift := fun g p => φ g p
  lift_smooth := fun g => (φ g).contMDiff
  lift_one := fun p => by simp
  lift_mul := fun g h p => by simp
  proj_lift := fun g p => (hS g).2 p
  lift_rot := fun g t p => by simpa using (hS g).1.2.1 t p
  lift_θ := fun g => by simpa using (hS g).1.1

/-- **The doubling, existence form** (exact statement of `exists_doubled_core`), from the lemmas of this file and of
`PrequantumLift`. -/
theorem exists_doubled_core' (P : Params) {F δ : Form2} (hF : ChargeForm P.gs F) (hδ : FormEquivariant δ)
    (hcl : TauCeti.mextDerivₗ 𝓘(ℝ, E6) 2 ((1 / 2 : ℝ) • F - δ) = 0)
    (hinv : FormPiInvariant ((1 / 2 : ℝ) • F - δ))
    (hint : ∀ S : Chain2, S.IsClosed → S.InHcirc →
      ∃ n : ℤ, plInt ((1 / 2 : ℝ) • F - δ) S = 2 * Real.pi * P.gs * n)
    (hdisc : ∀ j, (discChain j).InHcirc)
    (hrel : ∃ (u : Fin 30 → ℤ) (t : Fin 8 → ℝ), ∀ j,
      plInt ((1 / 2 : ℝ) • F - δ) (discChain j) = 2 * Real.pi * P.gs * ((u j : ℝ) + (Er *ᵥ t) j)) :
    ∃ (D₂ : EqPrequantumDatum 𝓘(ℝ, E6) HcircOpens ((1 / 2 : ℝ) • F - δ) Pi actPi 1 P.gs 𝓘(ℝ, E7))
      (L : TrivDatum P.gs (F - (2 : ℝ) • δ)), Nonempty (DblCore D₂ L) := by
  obtain ⟨b, r, ho, hr, hball, hseg, hcover⟩ := engineA_exists_cover
  let DA : EngineAData := ⟨P.gs, (1 / 2 : ℝ) • F - δ, P.gs_pos, hcl, hint, ptO, b, r, ho, hr, hball, hseg, hcover⟩
  obtain ⟨s, hs, hr0⟩ := DA.liftFam_relators hinv rfl hdisc
  obtain ⟨f', hf', hproj', hr'⟩ := generator_lifts_of_normalised P.gs_pos DA.datum
    (DA.liftFam hinv rfl hdisc) (fun i => DA.liftDiff_mem hinv _ _ _)
    (fun i p => Subtype.ext (DA.liftG_proj hinv (piGen_mem i) (engineL_seg_gen hdisc i) p)) s hs hr0 hrel
  obtain ⟨φ, hφ⟩ := presentation_lift f' hr'
  have hS := engineD_hS DA.datum f' hf' hproj' φ hφ
  have hF2 : FormEquivariant DA.F := engineD_equiv hF.equivariant hδ
  have hσo : toE6 (sigma ptO) ∈ engineA_U6 := by
    show toE6.symm (toE6 (sigma ptO)) ∈ Hcirc
    rw [Equiv.symm_apply_apply]
    exact Pihat_mapsTo_Hcirc (Subgroup.subset_closure (Or.inr rfl)) ho
  obtain ⟨m, hm⟩ := hcover _ hσo
  have hFL : F - (2 : ℝ) • δ = (2 : ℝ) • DA.F := engineD_form F δ
  have hcompat : ∀ p q : DA.P, DblCompat (engineD_D2 DA.datum φ hS) p q ↔ DA.compat p q := fun p q =>
    ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have hab : ∀ π : Pi, ∀ p q, DA.compat p q → DA.compat (φ π p) (φ (sigmaConj π) q) := fun π p q h =>
    (hcompat _ _).1 (DblCompat.lift ((hcompat p q).2 h) π)
  let ellP := fun π : Pi => DA.dbl_induced' hF2 _ hFL m hm (φ π) (φ (sigmaConj π)) (hS π).1 (hS _).1 (hab π)
  obtain ⟨sw, hsw1, hsw2, hsw3⟩ := DA.dbl_swap' hF2 _ hFL m hm
  refine ⟨engineD_D2 DA.datum φ hS, (DA.dblD _ hFL).datum, ⟨{
    dbl := DA.dbl _ hFL m
    ell := fun π => (ellP π).choose
    s := sw
    dbl_proj := fun p q h => DA.dbl_proj' hF2 _ hFL m hm p q ((hcompat p q).1 h)
    dbl_surj := fun x => by
      obtain ⟨p, q, hc, e⟩ := DA.dbl_surj' hF2 _ hFL m hm x
      exact ⟨p, q, (hcompat p q).2 hc, e⟩
    dbl_eq := fun p q p' q' h h' => DA.dbl_eq' hF2 _ hFL m hm p q p' q' ((hcompat p q).1 h) ((hcompat p' q').1 h')
    dbl_rot := fun t p q h => DA.dbl_rot' hF2 _ hFL m hm t p q ((hcompat p q).1 h)
    ell_dbl := fun π p q h => (ellP π).choose_spec.2 p q ((hcompat p q).1 h)
    s_dbl := fun p q h => hsw3 p q ((hcompat p q).1 h)
    ell_mem := fun π => (ellP π).choose_spec.1
    s_rot := hsw1
    s_theta := hsw2
    dbl_theta := fun γ₁ γ₂ h₁ h₂ hc =>
      DA.dbl_theta' hF2 _ hFL m hm γ₁ γ₂ h₁ h₂ (fun t => (hcompat _ _).1 (hc t)) }⟩⟩

end EinsteinSmallDiameter.Construction.PrequantumCert
