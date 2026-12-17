import EinsteinSmallDiameter.AHBuild.LandenAux1

/-!
# Helpers for `Landen.lean`, file 2: the derivative of `k₁`, the radial function, the profile

Proofs of the statements of `AHBuild/Landen.lean` (sections on `k1OfT_hasDerivAt`, `rOfMu`, the profile),
in the namespace `LandenAux2`.
-/

open scoped ContDiff Topology
open Filter EinsteinSmallDiameter.Construction EinsteinSmallDiameter.AHClassical
open EinsteinSmallDiameter.AHBuild.LandenAux1

namespace EinsteinSmallDiameter.AHBuild.LandenAux2

/-! ### Smoothness and derivative of `k1OfT` -/

/-- `kOf` is `C^∞` on `(π, ∞)`. -/
theorem kOf_contDiffOn : ContDiffOn ℝ ∞ kOf (Set.Ioi Real.pi) := by
  rw [ellBridge_kOf_eq]
  exact kOfB_contDiffOn

/-- `k1OfT` is `C^∞` on `(π, ∞)`. -/
theorem k1_contDiffOn : ContDiffOn ℝ ∞ k1OfT (Set.Ioi Real.pi) := by
  have hq : ∀ s ∈ Set.Ioi Real.pi, 0 < 1 - kOf s ^ 2 := by
    intro s hs
    obtain ⟨h0, h1, -⟩ := ellBridge_kOf_spec hs
    nlinarith
  have hc : ContDiffOn ℝ ∞ (fun s => Real.sqrt (1 - kOf s ^ 2)) (Set.Ioi Real.pi) :=
    (contDiffOn_const.sub (kOf_contDiffOn.pow 2)).sqrt fun s hs => (hq s hs).ne'
  rw [show k1OfT = fun s => (1 - Real.sqrt (1 - kOf s ^ 2)) / (1 + Real.sqrt (1 - kOf s ^ 2)) from
    funext k1OfT_eq]
  exact (contDiffOn_const.sub hc).div (contDiffOn_const.add hc) fun s _ => by positivity

/-- `k1OfT` is continuous at `t > π`. -/
theorem k1_continuousAt {t : ℝ} (ht : Real.pi < t) : ContinuousAt k1OfT t :=
  (k1_contDiffOn.continuousOn).continuousAt (Ioi_mem_nhds ht)

/-- `dk₁/dt = (1 − k₁)/(2(K₁ − k₁D₁))` (inverse of `x ↦ 2(1 + x)K(x)`). -/
theorem k1_hasDerivAt {t : ℝ} (ht : Real.pi < t) :
    HasDerivAt k1OfT
      ((1 - k1OfT t) / (2 * (Kmu (k1OfT t ^ 2) - k1OfT t * Dmu (k1OfT t ^ 2)))) t := by
  have h := k1_mem ht
  have hk2 : k1OfT t ^ 2 < 1 := by nlinarith
  have hm := KsubD_pos (k1 := k1OfT t) (by linarith) h.2
  have hK' := TauCeti.Real.hasDerivAt_legendreK hk2
  have hf := (((hasDerivAt_id (k1OfT t)).const_add 1).const_mul 2).mul hK'
  have hfg : ∀ᶠ y in 𝓝 t, (fun x => 2 * (1 + id x) * TauCeti.Real.legendreK x) (k1OfT y) = y := by
    filter_upwards [Ioi_mem_nhds ht] with y hy
    simp only [id]
    rw [← K_eq_legendre, ← Kmu_sq]
    exact (t_landen hy).symm
  -- the value of the derivative of `x ↦ 2(1 + x)K(x)` at `k₁`
  have hval : 2 * 1 * TauCeti.Real.legendreK (k1OfT t) + 2 * (1 + id (k1OfT t)) *
      ((TauCeti.Real.legendreEc (k1OfT t) - (1 - k1OfT t ^ 2) * TauCeti.Real.legendreK (k1OfT t)) /
        (k1OfT t * (1 - k1OfT t ^ 2))) =
      2 * (Kmu (k1OfT t ^ 2) - k1OfT t * Dmu (k1OfT t ^ 2)) / (1 - k1OfT t) := by
    simp only [id]
    rw [← K_eq_legendre, ← E_eq_legendre, ← Kmu_sq, ← Emu_sq, E1_eq (by linarith) h.2]
    generalize Kmu (k1OfT t ^ 2) = K
    generalize Dmu (k1OfT t ^ 2) = D
    generalize k1OfT t = k1 at h ⊢
    have h1 : 1 - k1 ≠ 0 := by linarith
    have h2 : 1 - k1 ^ 2 ≠ 0 := by nlinarith
    have h3 : k1 ≠ 0 := h.1.ne'
    have h4 : 1 + k1 ≠ 0 := by linarith
    field_simp
    ring
  rw [hval] at hf
  have hne : 2 * (Kmu (k1OfT t ^ 2) - k1OfT t * Dmu (k1OfT t ^ 2)) / (1 - k1OfT t) ≠ 0 :=
    (div_pos (by linarith) (by linarith)).ne'
  have := HasDerivAt.of_local_left_inverse (k1_continuousAt ht) hf hne hfg
  rwa [inv_div] at this

/-! ### The radial function -/

/-- `rOfMu μ = 2(1 + √μ) K(√μ)` for `μ ≥ 0`. -/
theorem rOfMu_eq' {μ : ℝ} (h0 : 0 ≤ μ) : rOfMu μ = 2 * (1 + Real.sqrt μ) * ellipticK (Real.sqrt μ) := by
  unfold rOfMu
  rw [← Kmu_sq (Real.sqrt μ), Real.sq_sqrt h0]

/-- `√μ < 1` for `μ < 1`. -/
theorem sqrt_lt_one' {μ : ℝ} (h1 : μ < 1) : Real.sqrt μ < 1 :=
  (Real.sqrt_lt' one_pos).2 (by linarith)

/-- `rOfMu μ = 2K(2√√μ/(1 + √μ))`. -/
theorem rOfMu_eq_K {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ < 1) :
    rOfMu μ = 2 * ellipticK (2 * Real.sqrt (Real.sqrt μ) / (1 + Real.sqrt μ)) := by
  rw [rOfMu_eq' h0, K_eq_legendre, K_eq_legendre,
    TauCeti.Real.legendreK_two_mul_sqrt_div_one_add (Real.sqrt_nonneg μ) (sqrt_lt_one' h1)]
  ring

/-- `rOfMu 0 = π`. -/
theorem rOfMu_zero' : rOfMu 0 = Real.pi := by
  rw [rOfMu_eq' le_rfl, Real.sqrt_zero, ellipticK_zero]
  ring

/-- `K(s) ≥ π/2` for `s ∈ [0, 1)`. -/
theorem K_ge {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) : Real.pi / 2 ≤ ellipticK s := by
  have := ellipticK_strictMonoOn.monotoneOn ⟨le_rfl, zero_lt_one⟩ ⟨h0, h1⟩ h0
  rwa [ellipticK_zero] at this

/-- `π < rOfMu μ` for `μ ∈ (0, 1)`. -/
theorem pi_lt_rOfMu' {μ : ℝ} (h0 : 0 < μ) (h1 : μ < 1) : Real.pi < rOfMu μ := by
  rw [rOfMu_eq' h0.le]
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.2 h0
  have hK := K_ge hs.le (sqrt_lt_one' h1)
  nlinarith [Real.pi_pos]

/-- `k1OfT (rOfMu μ) = √μ`. -/
theorem k1_rOfMu {μ : ℝ} (h0 : 0 < μ) (h1 : μ < 1) : k1OfT (rOfMu μ) = Real.sqrt μ := by
  have hs0 : 0 < Real.sqrt μ := Real.sqrt_pos.2 h0
  have hs1 := sqrt_lt_one' h1
  set s := Real.sqrt μ with hs
  have hg0 : 0 < 2 * Real.sqrt s / (1 + s) := by
    have : 0 < Real.sqrt s := Real.sqrt_pos.2 hs0
    positivity
  have hg2 := Real.sq_two_mul_sqrt_div_one_add_lt_one hs1.ne
  have hg1 : 2 * Real.sqrt s / (1 + s) < 1 := by nlinarith
  have hkof : kOf (rOfMu μ) = 2 * Real.sqrt s / (1 + s) :=
    kOf_eq hg0 hg1 (rOfMu_eq_K h0.le h1).symm
  rw [k1OfT_eq, hkof, Real.one_sub_sq_two_mul_sqrt_div_one_add hs0.le,
    Real.sqrt_sq (div_nonneg (by linarith) (by linarith))]
  have hp : 1 + s ≠ 0 := by linarith
  field_simp
  ring

/-- `rOfMu` is strictly increasing on `[0, 1)`. -/
theorem rOfMu_strictMono : StrictMonoOn rOfMu (Set.Ico 0 1) := by
  intro a ha b hb hab
  rw [rOfMu_eq' ha.1, rOfMu_eq' hb.1]
  have hs : Real.sqrt a < Real.sqrt b := Real.sqrt_lt_sqrt ha.1 hab
  have hKab : ellipticK (Real.sqrt a) < ellipticK (Real.sqrt b) :=
    ellipticK_strictMonoOn ⟨Real.sqrt_nonneg a, sqrt_lt_one' ha.2⟩
      ⟨Real.sqrt_nonneg b, sqrt_lt_one' hb.2⟩ hs
  have hKa := K_ge (Real.sqrt_nonneg a) (sqrt_lt_one' ha.2)
  have hsa := Real.sqrt_nonneg a
  nlinarith [Real.pi_pos]

/-- `rOfMu → ∞` as `μ → 1⁻`. -/
theorem rOfMu_tendsto : Tendsto rOfMu (𝓝[<] 1) atTop := by
  have hs : Tendsto Real.sqrt (𝓝[<] 1) (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have := (Real.continuous_sqrt.tendsto 1)
      rw [Real.sqrt_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact sqrt_lt_one' hx
  have h2 : Tendsto (fun μ => 2 * ellipticK (Real.sqrt μ)) (𝓝[<] 1) atTop :=
    Tendsto.const_mul_atTop two_pos (ellipticK_tendsto_one.comp hs)
  refine tendsto_atTop_mono' _ ?_ h2
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with μ hμ
  rw [rOfMu_eq' hμ.1.le]
  have hK := K_ge (Real.sqrt_nonneg μ) (sqrt_lt_one' hμ.2)
  have hsa := Real.sqrt_nonneg μ
  nlinarith [Real.pi_pos]

/-! ### The profile -/

/-- Derivative of a diagonal matrix of functions. -/
theorem hasDerivAt_mdiag {f g h : ℝ → ℝ} {a b c t : ℝ} (hf : HasDerivAt f a t) (hg : HasDerivAt g b t)
    (hh : HasDerivAt h c t) : HasDerivAt (fun s => mdiag (f s) (g s) (h s)) (mdiag a b c) t := by
  rw [hasDerivAt_pi]
  intro i
  rw [hasDerivAt_pi]
  intro j
  unfold mdiag
  fin_cases i <;> fin_cases j <;> simp [hf, hg, hh, hasDerivAt_const]

/-- Smoothness of a diagonal matrix of functions. -/
theorem contDiffAt_mdiag {f g h : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ ∞ f t) (hg : ContDiffAt ℝ ∞ g t)
    (hh : ContDiffAt ℝ ∞ h t) : ContDiffAt ℝ ∞ (fun s => mdiag (f s) (g s) (h s)) t := by
  rw [contDiffAt_pi]
  intro i
  rw [contDiffAt_pi]
  intro j
  unfold mdiag
  fin_cases i <;> fin_cases j <;> simp [hf, hg, hh, contDiffAt_const]

/-- The unfolded profile. -/
theorem LamK1_k1_eq :
    (fun s => LamK1 (k1OfT s)) = fun s => mdiag (lamTop (k1OfT s ^ 2))
      (-lamTop (k1OfT s ^ 2) / 2 + alphaC * k1OfT s) (-lamTop (k1OfT s ^ 2) / 2 - alphaC * k1OfT s) := by
  funext s
  unfold LamK1
  rfl

/-- `2/3 − k₁²/2 > 0`. -/
theorem lam_arg_pos {t : ℝ} (ht : Real.pi < t) : 0 < 2 / 3 - k1OfT t ^ 2 / 2 := by
  have h := k1_mem ht
  nlinarith

/-- Derivative of `t ↦ λ₁(k₁(t)²)`. -/
theorem lamTop_hasDerivAt {t : ℝ} (ht : Real.pi < t) :
    HasDerivAt (fun s => lamTop (k1OfT s ^ 2))
      (-(k1OfT t * ((1 - k1OfT t) / (2 * (Kmu (k1OfT t ^ 2) - k1OfT t * Dmu (k1OfT t ^ 2))))) /
        (2 * lamTop (k1OfT t ^ 2))) t := by
  have hk := k1_hasDerivAt ht
  have h2 := ((hk.pow 2).div_const 2).const_sub (2 / 3)
  have h3 := h2.sqrt (lam_arg_pos ht).ne'
  simp only [Pi.pow_apply] at h3
  unfold lamTop
  convert h3 using 1
  generalize (1 - k1OfT t) / (2 * (Kmu (k1OfT t ^ 2) - k1OfT t * Dmu (k1OfT t ^ 2))) = d
  push_cast
  ring

/-- The profile's derivative. -/
theorem LamK1_hasDerivAt {t : ℝ} (ht : Real.pi < t) :
    HasDerivAt (fun s => LamK1 (k1OfT s))
      (mdiag (-(k1OfT t * ((1 - k1OfT t) / (2 * (Kmu (k1OfT t ^ 2) - k1OfT t * Dmu (k1OfT t ^ 2))))) /
          (2 * lamTop (k1OfT t ^ 2)))
        (-(-(k1OfT t * ((1 - k1OfT t) / (2 * (Kmu (k1OfT t ^ 2) - k1OfT t * Dmu (k1OfT t ^ 2))))) /
            (2 * lamTop (k1OfT t ^ 2))) / 2 +
          alphaC * ((1 - k1OfT t) / (2 * (Kmu (k1OfT t ^ 2) - k1OfT t * Dmu (k1OfT t ^ 2)))))
        (-(-(k1OfT t * ((1 - k1OfT t) / (2 * (Kmu (k1OfT t ^ 2) - k1OfT t * Dmu (k1OfT t ^ 2))))) /
            (2 * lamTop (k1OfT t ^ 2))) / 2 -
          alphaC * ((1 - k1OfT t) / (2 * (Kmu (k1OfT t ^ 2) - k1OfT t * Dmu (k1OfT t ^ 2))))))
      t := by
  have hL := lamTop_hasDerivAt ht
  have hk := k1_hasDerivAt ht
  rw [LamK1_k1_eq]
  exact hasDerivAt_mdiag hL ((hL.neg.div_const 2).add (hk.const_mul alphaC))
    ((hL.neg.div_const 2).sub (hk.const_mul alphaC))

/-- The profile is `C^∞` at `t > π`. -/
theorem LamK1_contDiffAt {t : ℝ} (ht : Real.pi < t) : ContDiffAt ℝ ∞ (fun s => LamK1 (k1OfT s)) t := by
  have hk : ContDiffAt ℝ ∞ k1OfT t := k1_contDiffOn.contDiffAt (Ioi_mem_nhds ht)
  have hL : ContDiffAt ℝ ∞ (fun s => lamTop (k1OfT s ^ 2)) t := by
    unfold lamTop
    exact (contDiffAt_const.sub ((hk.pow 2).div_const 2)).sqrt (lam_arg_pos ht).ne'
  rw [LamK1_k1_eq]
  exact contDiffAt_mdiag hL ((hL.neg.div_const 2).add (contDiffAt_const.mul hk))
    ((hL.neg.div_const 2).sub (contDiffAt_const.mul hk))

end EinsteinSmallDiameter.AHBuild.LandenAux2
