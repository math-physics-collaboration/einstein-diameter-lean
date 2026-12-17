import EinsteinSmallDiameter.Construction.NearPlaneHard1

/-!
# Helpers of `NearPlaneHard2`: a closed, odd, radial `1`-form on `ℝ³ × B_r` vanishes

`nph2_closed_odd_radial_zero`: if `om` is a smooth covector field on `{(n, X) : ‖X‖ < r}` which is closed for `X ≠ 0`,
vanishes on the radial field `(0, X)` and is odd, `om(n, −X)(w₁, −w₂) = −om(n, X)(w₁, w₂)`, then `om = 0`.
Proof: `φ(t) = om(n, tX)(w₁, t w₂)` has `φ' = 0` for `t ≠ 0` (closedness and the derivative of the radial identity),
`φ(1) = φ(0) = om(n,0)(w₁,0) = 0` (oddness).
-/

open scoped ContDiff Manifold
open Topology
namespace EinsteinSmallDiameter.Construction.PrequantumCert
open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction AHEndModel

theorem nph2_closed_odd_radial_zero_ne {r : ℝ} (om : E3 × E3 → (E3 × E3 →L[ℝ] ℝ))
    (hom : ContDiffOn ℝ ∞ om {p | ‖p.2‖ < r})
    (hcl : ∀ p : E3 × E3, 0 < ‖p.2‖ → ‖p.2‖ < r → ∀ u v, fderiv ℝ om p u v = fderiv ℝ om p v u)
    (hrad : ∀ n X : E3, ‖X‖ < r → om (n, X) (0, X) = 0)
    (hodd : ∀ (n X : E3) (w : E3 × E3), ‖X‖ < r → om (n, -X) (w.1, -w.2) = - om (n, X) w)
    (n X : E3) (w : E3 × E3) (hX : ‖X‖ < r) (hX0 : X ≠ 0) : om (n, X) w = 0 := by
  have hUo : IsOpen {p : E3 × E3 | ‖p.2‖ < r} := isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  have hωd : ∀ p : E3 × E3, ‖p.2‖ < r → DifferentiableAt ℝ om p := fun p hp =>
    (hom.differentiableOn (by simp)).differentiableAt (hUo.mem_nhds hp)
  let pt : ℝ → E3 × E3 := fun t => (n, t • X)
  have hpt : ∀ t : ℝ, HasDerivAt pt ((0 : E3), X) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => t • X) X t := by simpa using (hasDerivAt_id t).smul_const X
    exact (hasDerivAt_const t n).prodMk h1
  let φ : ℝ → ℝ := fun t => om (n, t • X) (w.1, t • w.2)
  have hnorm : ∀ t : ℝ, ‖(pt t).2‖ = |t| * ‖X‖ := fun t => by
    show ‖t • X‖ = _; rw [norm_smul, Real.norm_eq_abs]
  have hgood : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → ‖(pt t).2‖ < r := by
    intro t ht
    rw [hnorm, abs_of_nonneg ht.1]
    nlinarith [norm_nonneg X, ht.2]
  have hφ : ∀ t : ℝ, ‖(pt t).2‖ < r → HasDerivAt φ
      (fderiv ℝ om (pt t) ((0 : E3), X) (w.1, t • w.2) + om (pt t) ((0 : E3), w.2)) t := by
    intro t ht
    have hc : HasDerivAt (fun s : ℝ => om (pt s)) (fderiv ℝ om (pt t) ((0 : E3), X)) t := by
      have := ((hωd _ ht).hasFDerivAt).comp_hasDerivAt t (hpt t)
      exact this
    have hu : HasDerivAt (fun s : ℝ => ((w.1, s • w.2) : E3 × E3)) ((0 : E3), w.2) t := by
      have h1 : HasDerivAt (fun s : ℝ => s • w.2) w.2 t := by simpa using (hasDerivAt_id t).smul_const w.2
      exact (hasDerivAt_const t w.1).prodMk h1
    have := hc.clm_apply hu
    simpa [φ, pt] using this
  -- the derivative vanishes for `t ∈ (0, 1]`
  have hzero : ∀ t : ℝ, t ∈ Set.Ioc (0 : ℝ) 1 →
      fderiv ℝ om (pt t) ((0 : E3), X) (w.1, t • w.2) + om (pt t) ((0 : E3), w.2) = 0 := by
    intro t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    have hgt := hgood t ⟨ht.1.le, ht.2⟩
    have hp : 0 < ‖(pt t).2‖ := by rw [hnorm, abs_of_pos ht.1]; exact mul_pos ht.1 (norm_pos_iff.2 hX0)
    have hsymm := hcl (pt t) hp hgt ((0 : E3), X) (w.1, t • w.2)
    -- derivative of the radial identity in the direction `b = (w.1, t • w.2)` at `pt t`
    set b : E3 × E3 := (w.1, t • w.2) with hb
    have hline : HasDerivAt (fun s : ℝ => (pt t) + s • b) b 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add (pt t)
    have hlin0 : (fun s : ℝ => (pt t) + s • b) 0 = pt t := by simp
    have hcc : HasDerivAt (fun s : ℝ => om ((pt t) + s • b)) (fderiv ℝ om (pt t) b) 0 := by
      have h1 : HasFDerivAt om (fderiv ℝ om (pt t) ) ((fun s : ℝ => (pt t) + s • b) 0) := by
        rw [hlin0]; exact (hωd _ hgt).hasFDerivAt
      exact h1.comp_hasDerivAt (0 : ℝ) hline
    have hvv : HasDerivAt (fun s : ℝ => (((0 : E3), (pt t).2 + s • b.2) : E3 × E3)) ((0 : E3), b.2) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => (pt t).2 + s • b.2) b.2 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b.2).const_add (pt t).2
      exact (hasDerivAt_const (0 : ℝ) (0 : E3)).prodMk h1
    have hmain := hcc.clm_apply hvv
    -- the function is identically zero near `0`
    have hev : (fun s : ℝ => om ((pt t) + s • b) ((0 : E3), (pt t).2 + s • b.2)) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
      have hcont : Continuous (fun s : ℝ => ‖((pt t) + s • b).2‖) := by fun_prop
      have hnb : ∀ᶠ s in 𝓝 (0 : ℝ), ‖((pt t) + s • b).2‖ < r :=
        (hcont.tendsto 0).eventually (isOpen_Iio.mem_nhds (by simpa using hgt))
      filter_upwards [hnb] with s hs
      exact hrad ((pt t) + s • b).1 ((pt t) + s • b).2 hs
    have hzero' : HasDerivAt (fun s : ℝ => om ((pt t) + s • b) ((0 : E3), (pt t).2 + s • b.2)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
    have huniq := hmain.unique hzero'
    simp only [hlin0, zero_smul, add_zero] at huniq
    -- huniq : fderiv om (pt t) b ((0, (pt t).2)) + om (pt t) (0, b.2) = 0
    have e1 : fderiv ℝ om (pt t) b ((0 : E3), (pt t).2) = t * fderiv ℝ om (pt t) b ((0 : E3), X) := by
      have : ((0 : E3), (pt t).2) = t • ((0 : E3), X) := by simp [pt]
      rw [this, map_smul]; rfl
    have e2 : om (pt t) ((0 : E3), b.2) = t * om (pt t) ((0 : E3), w.2) := by
      have : ((0 : E3), b.2) = t • ((0 : E3), w.2) := by simp [hb]
      rw [this, map_smul]; rfl
    rw [e1, e2] at huniq
    have h3 : t * (fderiv ℝ om (pt t) b ((0 : E3), X) + om (pt t) ((0 : E3), w.2)) = 0 := by linarith
    have h4 := (mul_eq_zero.1 h3).resolve_left ht0
    rw [hsymm]; exact h4
  -- `φ` is continuous on `[0,1]`, constant on `(0,1]`
  have hcont : ContinuousOn φ (Set.Icc (0 : ℝ) 1) := fun t ht =>
    (hφ t (hgood t ht)).continuousAt.continuousWithinAt
  have hconst : ∀ ε : ℝ, ε ∈ Set.Ioc (0 : ℝ) 1 → φ 1 = φ ε := by
    intro ε hε
    have := constant_of_has_deriv_right_zero (f := φ) (a := ε) (b := 1)
      (hcont.mono (Set.Icc_subset_Icc hε.1.le le_rfl)) (fun x hx => by
        have hxmem : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_of_lt_of_le hε.1 hx.1, hx.2.le⟩
        have := hφ x (hgood x ⟨hxmem.1.le, hxmem.2⟩)
        rw [hzero x hxmem] at this
        exact this.hasDerivWithinAt) 1 ⟨hε.2, le_rfl⟩
    exact this
  have hφ01 : φ 1 = φ 0 := by
    have hclosed : IsClosed (Set.Icc (0 : ℝ) 1 ∩ φ ⁻¹' {φ 1}) :=
      hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hsub : Set.Ioc (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 ∩ φ ⁻¹' {φ 1} := fun ε hε =>
      ⟨⟨hε.1.le, hε.2⟩, (hconst ε hε).symm⟩
    have h0 : (0 : ℝ) ∈ closure (Set.Ioc (0 : ℝ) 1) := by rw [closure_Ioc (by norm_num)]; simp
    have := (closure_minimal hsub hclosed) h0
    exact this.2.symm
  have hφ0 : φ 0 = 0 := by
    have h := hodd n 0 (w.1, 0) (by simpa using (show (0:ℝ) < r from lt_of_le_of_lt (norm_nonneg X) hX))
    simp only [neg_zero] at h
    have : φ 0 = om (n, 0) (w.1, 0) := by simp [φ]
    rw [this]
    linarith
  have h1 : φ 1 = om (n, X) w := by simp [φ]
  rw [← h1, hφ01, hφ0]

theorem nph2_closed_odd_radial_zero {r : ℝ} (om : E3 × E3 → (E3 × E3 →L[ℝ] ℝ))
    (hom : ContDiffOn ℝ ∞ om {p | ‖p.2‖ < r})
    (hcl : ∀ p : E3 × E3, 0 < ‖p.2‖ → ‖p.2‖ < r → ∀ u v, fderiv ℝ om p u v = fderiv ℝ om p v u)
    (hrad : ∀ n X : E3, ‖X‖ < r → om (n, X) (0, X) = 0)
    (hodd : ∀ (n X : E3) (w : E3 × E3), ‖X‖ < r → om (n, -X) (w.1, -w.2) = - om (n, X) w) :
    ∀ (n X : E3) (w : E3 × E3), ‖X‖ < r → om (n, X) w = 0 := by
  intro n X w hX
  by_cases hX0 : X = 0
  · subst hX0
    have hr : 0 < r := by simpa using hX
    -- continuity at `(n, 0)` along `X_k = (1/(k+1)) e`
    let e : E3 := EuclideanSpace.single 0 1
    have hcontAt : ContinuousAt om (n, 0) :=
      (hom.continuousOn).continuousAt ((isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds
        (by simpa using hr))
    have hlim : Filter.Tendsto (fun s : ℝ => (n, s • e)) (𝓝[≠] 0) (𝓝 (n, (0 : E3))) := by
      have : Continuous (fun s : ℝ => ((n, s • e) : E3 × E3)) := by fun_prop
      simpa using ((this.continuousAt (x := (0 : ℝ))).tendsto).mono_left nhdsWithin_le_nhds
    have h1 := (hcontAt.tendsto.comp hlim)
    have h2 : ∀ᶠ s in 𝓝[≠] (0 : ℝ), om (n, s • e) w = 0 := by
      have hs : ∀ᶠ s in 𝓝 (0 : ℝ), ‖s • e‖ < r := by
        have : Continuous (fun s : ℝ => ‖s • e‖) := by fun_prop
        exact (this.tendsto 0).eventually (isOpen_Iio.mem_nhds (by simpa using hr))
      filter_upwards [nhdsWithin_le_nhds hs, self_mem_nhdsWithin] with s hs hs0
      refine nph2_closed_odd_radial_zero_ne om hom hcl hrad hodd n (s • e) w hs ?_
      intro h
      have : s = 0 ∨ e = 0 := smul_eq_zero.1 h
      rcases this with h | h
      · exact hs0 h
      · have := congrFun (congrArg (fun x : E3 => x.ofLp) h) 0
        simp [e] at this
    have h3 : Filter.Tendsto (fun s : ℝ => om (n, s • e) w) (𝓝[≠] 0) (𝓝 (om (n, 0) w)) := by
      have := (ContinuousLinearMap.apply ℝ ℝ w).continuous.continuousAt.tendsto.comp h1
      exact this
    have h4 : Filter.Tendsto (fun s : ℝ => om (n, s • e) w) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (h2.mono fun s hs => hs.symm)
    exact tendsto_nhds_unique h3 h4
  · exact nph2_closed_odd_radial_zero_ne om hom hcl hrad hodd n X w hX hX0

end EinsteinSmallDiameter.Construction.PrequantumCert
