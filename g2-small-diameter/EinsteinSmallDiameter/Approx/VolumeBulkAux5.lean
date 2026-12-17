import EinsteinSmallDiameter.Approx.VolumeBulkAux4

/-!
# Helpers for `VolumeBulk`: assembly of `bulkVol_upper`, `bulkVol_lower`
-/

open MeasureTheory Set Filter
open scoped ENNReal Manifold Topology ContDiff

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil BulkTorsion

local notation "𝓘₇" => 𝓘(ℝ, E7)

section Assembly

variable {I : ConstructionInput} {K : ℝ → ℝ}

/-- Local injectivity of `toWithMetric ∘ bulkMap ∘ f` near a point where `f` is locally injective. -/
theorem vbx_loc_inj (S : ApproxSolution I (l4Inputs I) K) (hgs : I.P.gs < I.P.LT)
    (hLb : I.P.LT < Scales.Lb I.P) (hτ : Scales.τ₀ I.P ≠ 0) (f : E7 → BulkCover I.D) (x : E7)
    (hfc : ContMDiffAt 𝓘₇ 𝓘₇ ∞ f x) (hV : ∃ V ∈ 𝓝 x, Set.InjOn f V) :
    ∃ V ∈ 𝓝 x, Set.InjOn (fun y => TauCeti.WithMetric.toWithMetric
      (Assembly.formMetric (S.datum hgs hLb hτ)) (bulkMap I (f y))) V := by
  obtain ⟨V, hV, hVi⟩ := hV
  obtain ⟨Φ, hΦx, hΦ⟩ := bulkMap_localDiffeo I (f x)
  have hn : f ⁻¹' Φ.source ∈ 𝓝 x := hfc.continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds hΦx)
  refine ⟨V ∩ f ⁻¹' Φ.source, Filter.inter_mem hV hn, ?_⟩
  intro y hy y' hy' h
  have h1 : bulkMap I (f y) = bulkMap I (f y') := (TauCeti.WithMetric.toWithMetric_inj (g := Assembly.formMetric (S.datum hgs hLb hτ))).1 h
  rw [hΦ hy.2, hΦ hy'.2] at h1
  exact hVi hy.1 hy'.1 (Φ.toPartialEquiv.injOn hy.2 hy'.2 h1)

/-- The upper bound for the `g_app`-volume of the bulk part over `B`. -/
theorem vbx_vol_upper (S : ApproxSolution I (l4Inputs I) K) (hgs : I.P.gs < I.P.LT)
    (hLb : I.P.LT < Scales.Lb I.P) (hτ : Scales.τ₀ I.P ≠ 0) (B : Set E6) (hB : MeasurableSet B)
    (hR : ∀ z ∈ B, I.P.R < rmin I.P.L2 I.P.L3 I.P.LT (toE6.symm z)) (Cm : ℝ) (hCm : 0 ≤ Cm)
    (hcmp : ∀ p : BulkCover I.D, toE6 (bulkProj I.D p) ∈ B → ∀ v : E7,
      Assembly.formInner (atPoint S.φ (bulkMap I p)) (mfderiv 𝓘₇ 𝓘₇ (bulkMap I) p v)
        (mfderiv 𝓘₇ 𝓘₇ (bulkMap I) p v) ≤ Cm * coframeSq p v) :
    rvol (S.datum hgs hLb hτ) {z | z.ofWithMetric ∈ bulkMap I '' {p | toE6 (bulkProj I.D p) ∈ B}} ≤
      ENNReal.ofReal (Real.sqrt Cm ^ 7 * (2 * Real.pi * I.P.gs * I.P.LT ^ 2 * I.P.L2 ^ 2 * I.P.L3 ^ 2)) *
        volume B := by
  obtain ⟨f, Sn, hSm, hSsum, hcover, hinj, hloc⟩ := vbx_param_cover I B hB hR
  set D := S.datum hgs hLb hτ with hD
  set g := Assembly.formMetric D with hg
  set Kc : ℝ := Real.sqrt Cm ^ 7 * (I.P.gs * I.P.LT ^ 2 * I.P.L2 ^ 2 * I.P.L3 ^ 2) with hKc
  have hKc0 : 0 ≤ Kc := by
    have := I.P.gs_pos; have := I.P.LT_pos; have := I.P.L2_pos; have := I.P.L3_pos
    positivity
  have hset : {z : TauCeti.WithMetric g | z.ofWithMetric ∈ bulkMap I '' {p | toE6 (bulkProj I.D p) ∈ B}} ⊆
      ⋃ n, (fun x => TauCeti.WithMetric.toWithMetric g (bulkMap I (f n x))) '' Sn n := by
    intro z hz
    obtain ⟨p, hp, hpz⟩ := hz
    have : p ∈ ⋃ n, f n '' Sn n := by rw [← hcover]; exact hp
    obtain ⟨n, x, hx, rfl⟩ := mem_iUnion.1 this
    refine mem_iUnion.2 ⟨n, x, hx, ?_⟩
    exact TauCeti.WithMetric.ext hpz
  have hterm : ∀ n, rvol D ((fun x => TauCeti.WithMetric.toWithMetric g (bulkMap I (f n x))) '' Sn n) ≤
      ENNReal.ofReal Kc * volume (Sn n) := by
    intro n
    have hfd : ∀ x ∈ Sn n, MDifferentiableAt 𝓘₇ 𝓘₇ (f n) x := fun x hx =>
      (hloc n x hx).2.1.mdifferentiableAt (by simp)
    have h1 := vg_image_le_lintegral (I := 𝓘₇) (M := TauCeti.WithMetric g) G2.eb.toBasis rfl (hSm n)
      (f := fun x => TauCeti.WithMetric.toWithMetric g (bulkMap I (f n x)))
      (fun x hx => vbx_loc_inj S hgs hLb hτ (f n) x (hloc n x hx).2.1 (hloc n x hx).2.2.1)
      (fun x hx => by
        have hb : MDifferentiableAt 𝓘₇ 𝓘₇ (bulkMap I) (f n x) :=
          ((bulkMap_smooth I) (f n x)).mdifferentiableAt (by simp)
        exact (TauCeti.WithMetric.hasMFDerivAt_toWithMetric (g := g) _).mdifferentiableAt.comp x
          (hb.comp x (hfd x hx)))
    refine h1.trans ?_
    calc ∫⁻ x in Sn n, ENNReal.ofReal (TauCeti.riemannianJacobian (I := 𝓘₇) G2.eb.toBasis
          (fun x => TauCeti.WithMetric.toWithMetric g (bulkMap I (f n x))) x) ∂G2.eb.toBasis.addHaar
        ≤ ∫⁻ x in Sn n, ENNReal.ofReal Kc ∂G2.eb.toBasis.addHaar := by
          refine setLIntegral_mono' (hSm n) fun x hx => ENNReal.ofReal_le_ofReal ?_
          obtain ⟨hxB, hfc, hinj', hproj, hθ⟩ := hloc n x hx
          have hp0 : toE6 (bulkProj I.D (f n x)) ∈ B := by
            rw [hproj.self_of_nhds]; exact hxB
          exact vbx_J_upper S hgs hLb hτ (f n) x (hfd x hx) hproj hθ hCm (hcmp _ hp0)
      _ = ENNReal.ofReal Kc * volume (Sn n) := by
          rw [setLIntegral_const, G2.eb.addHaar_eq_volume]
          rfl
  calc rvol D {z | z.ofWithMetric ∈ bulkMap I '' {p | toE6 (bulkProj I.D p) ∈ B}}
      ≤ rvol D (⋃ n, (fun x => TauCeti.WithMetric.toWithMetric g (bulkMap I (f n x))) '' Sn n) :=
        measure_mono hset
    _ ≤ ∑' n, rvol D ((fun x => TauCeti.WithMetric.toWithMetric g (bulkMap I (f n x))) '' Sn n) :=
        measure_iUnion_le _
    _ ≤ ∑' n, ENNReal.ofReal Kc * volume (Sn n) := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal Kc * (ENNReal.ofReal (2 * Real.pi) * volume B) := by
        rw [ENNReal.tsum_mul_left, hSsum]
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hKc0]
        congr 2
        simp only [hKc]; ring

theorem vbx_bulkProj_smul (g : Pihat) (p : BulkCover I.D) :
    bulkProj I.D (g • p) = (g.1 : H → H) (bulkProj I.D p) := by
  show ((I.D.proj (I.D.lift g p.1) : HcircOpens) : H) = _
  rw [I.D.proj_lift]
  rfl

/-- The lower bound for the `g_app`-volume of the bulk part over a wandering set `B`. -/
theorem vbx_vol_lower (S : ApproxSolution I (l4Inputs I) K) (hgs : I.P.gs < I.P.LT)
    (hLb : I.P.LT < Scales.Lb I.P) (hτ : Scales.τ₀ I.P ≠ 0) (B : Set E6) (hB : MeasurableSet B)
    (hR : ∀ z ∈ B, I.P.R < rmin I.P.L2 I.P.L3 I.P.LT (toE6.symm z))
    (hwand : ∀ π ∈ Pihat, π ≠ 1 → ∀ z ∈ B, toE6 ((π : H → H) (toE6.symm z)) ∉ B) (c : ℝ) (hc : 0 ≤ c)
    (hcmp : ∀ p : BulkCover I.D, toE6 (bulkProj I.D p) ∈ B → ∀ v : E7,
      c * coframeSq p v ≤ Assembly.formInner (atPoint S.φ (bulkMap I p)) (mfderiv 𝓘₇ 𝓘₇ (bulkMap I) p v)
        (mfderiv 𝓘₇ 𝓘₇ (bulkMap I) p v)) :
    ENNReal.ofReal (Real.sqrt c ^ 7 * (2 * Real.pi * I.P.gs * I.P.LT ^ 2 * I.P.L2 ^ 2 * I.P.L3 ^ 2)) *
        volume B ≤ rvol (S.datum hgs hLb hτ)
          {z | z.ofWithMetric ∈ bulkMap I '' {p | toE6 (bulkProj I.D p) ∈ B}} := by
  obtain ⟨f, Sn, hSm, hSsum, hcover, hinj, hloc⟩ := vbx_param_cover I B hB hR
  set D := S.datum hgs hLb hτ with hD
  set g := Assembly.formMetric D with hg
  set Kc : ℝ := Real.sqrt c ^ 7 * (I.P.gs * I.P.LT ^ 2 * I.P.L2 ^ 2 * I.P.L3 ^ 2) with hKc
  have hKc0 : 0 ≤ Kc := by
    have := I.P.gs_pos; have := I.P.LT_pos; have := I.P.L2_pos; have := I.P.L3_pos
    positivity
  let F : ℕ → E7 → TauCeti.WithMetric g := fun n x => TauCeti.WithMetric.toWithMetric g (bulkMap I (f n x))
  -- joint injectivity of the images
  have hFinj : ∀ n m x y, x ∈ Sn n → y ∈ Sn m → F n x = F m y → n = m ∧ x = y := by
    intro n m x y hx hy hxy
    have h1 : bulkMap I (f n x) = bulkMap I (f m y) :=
      (TauCeti.WithMetric.toWithMetric_inj (g := g)).1 hxy
    obtain ⟨γ, hγ⟩ := vbulk_eq_iff I _ _ h1
    have hpx := (hloc n x hx).2.2.2.1.self_of_nhds
    have hpy := (hloc m y hy).2.2.2.1.self_of_nhds
    have hxB := (hloc n x hx).1
    have hyB := (hloc m y hy).1
    have hγ1 : γ = 1 := by
      by_contra hne
      have hne' : γ.1 ≠ 1 := fun h => hne (Subtype.ext h)
      have := hwand γ.1 γ.2 hne' (first6' x) hxB
      apply this
      have e1 : bulkProj I.D (f m y) = (γ.1 : H → H) (bulkProj I.D (f n x)) := by
        rw [hγ, vbx_bulkProj_smul]
      have e2 : toE6.symm (first6' y) = (γ.1 : H → H) (toE6.symm (first6' x)) := by
        rw [← hpx, ← hpy, toE6.symm_apply_apply, toE6.symm_apply_apply]; exact e1
      rw [← e2]; simpa using hyB
    rw [hγ1, one_smul] at hγ
    exact hinj n m x y hx hy hγ.symm
  have hFmeas : ∀ n, MeasurableSet (F n '' Sn n) := by
    intro n
    have hfd : ∀ x ∈ Sn n, MDifferentiableAt 𝓘₇ 𝓘₇ (f n) x := fun x hx =>
      (hloc n x hx).2.1.mdifferentiableAt (by simp)
    have hc : ContinuousOn (F n) (Sn n) := by
      intro x hx
      have hb : MDifferentiableAt 𝓘₇ 𝓘₇ (bulkMap I) (f n x) :=
        ((bulkMap_smooth I) (f n x)).mdifferentiableAt (by simp)
      exact ((TauCeti.WithMetric.hasMFDerivAt_toWithMetric (g := g) _).mdifferentiableAt.comp x
          (hb.comp x (hfd x hx))).continuousAt.continuousWithinAt
    exact (hSm n).image_of_continuousOn_injOn_chartedSpace E7 E7 hc
      (fun x hx y hy h => (hFinj n n x y hx hy h).2)
  have hdisj : Pairwise (Function.onFun Disjoint fun n => F n '' Sn n) := by
    intro n m hnm
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    exact hnm (hFinj m n y x hy hx hxy).1.symm
  have hsub : (⋃ n, F n '' Sn n) ⊆
      {z : TauCeti.WithMetric g | z.ofWithMetric ∈ bulkMap I '' {p | toE6 (bulkProj I.D p) ∈ B}} := by
    intro z hz
    obtain ⟨n, x, hx, rfl⟩ := mem_iUnion.1 hz
    refine ⟨f n x, ?_, rfl⟩
    rw [hcover]
    exact mem_iUnion.2 ⟨n, x, hx, rfl⟩
  have hterm : ∀ n, ENNReal.ofReal Kc * volume (Sn n) ≤ rvol D (F n '' Sn n) := by
    intro n
    have hfd : ∀ x ∈ Sn n, MDifferentiableAt 𝓘₇ 𝓘₇ (f n) x := fun x hx =>
      (hloc n x hx).2.1.mdifferentiableAt (by simp)
    have h1 := G2.eb.toBasis.setLIntegral_riemannianVolume_image_of_injOn (I := 𝓘₇) (M := TauCeti.WithMetric g)
      rfl (hSm n) (f := F n) (fun x hx y hy h => (hFinj n n x y hx hy h).2)
      (fun x hx => by
        have hb : MDifferentiableAt 𝓘₇ 𝓘₇ (bulkMap I) (f n x) :=
          ((bulkMap_smooth I) (f n x)).mdifferentiableAt (by simp)
        exact (TauCeti.WithMetric.hasMFDerivAt_toWithMetric (g := g) _).mdifferentiableAt.comp x
          (hb.comp x (hfd x hx))) (fun _ => 1)
    simp only [lintegral_const, Measure.restrict_apply_univ, one_mul, mul_one] at h1
    show ENNReal.ofReal Kc * volume (Sn n) ≤ TauCeti.riemannianVolume 𝓘₇ (TauCeti.WithMetric g) (F n '' Sn n)
    rw [h1]
    calc ENNReal.ofReal Kc * volume (Sn n) = ∫⁻ x in Sn n, ENNReal.ofReal Kc ∂G2.eb.toBasis.addHaar := by
          rw [setLIntegral_const, G2.eb.addHaar_eq_volume]
          rfl
      _ ≤ _ := by
          refine setLIntegral_mono' (hSm n) fun x hx => ENNReal.ofReal_le_ofReal ?_
          obtain ⟨hxB, hfc, hinj', hproj, hθ⟩ := hloc n x hx
          have hp0 : toE6 (bulkProj I.D (f n x)) ∈ B := by
            rw [hproj.self_of_nhds]; exact hxB
          exact vbx_J_lower S hgs hLb hτ (f n) x (hfd x hx) hproj hθ hc (hcmp _ hp0)
  calc ENNReal.ofReal (Real.sqrt c ^ 7 * (2 * Real.pi * I.P.gs * I.P.LT ^ 2 * I.P.L2 ^ 2 * I.P.L3 ^ 2)) *
        volume B = ENNReal.ofReal Kc * (ENNReal.ofReal (2 * Real.pi) * volume B) := by
        conv_rhs => rw [← mul_assoc, ← ENNReal.ofReal_mul hKc0]
        congr 2
        simp only [hKc]; ring
    _ = ∑' n, ENNReal.ofReal Kc * volume (Sn n) := by
        rw [ENNReal.tsum_mul_left, hSsum]
    _ ≤ ∑' n, rvol D (F n '' Sn n) := ENNReal.tsum_le_tsum hterm
    _ = rvol D (⋃ n, F n '' Sn n) := (measure_iUnion hdisj hFmeas).symm
    _ ≤ _ := measure_mono hsub

end Assembly

end Approx
end EinsteinSmallDiameter
