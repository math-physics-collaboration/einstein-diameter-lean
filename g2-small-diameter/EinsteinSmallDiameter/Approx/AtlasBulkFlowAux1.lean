import EinsteinSmallDiameter.Approx.AtlasBulkAux9

/-!
# Bulk atlas, flow auxiliary 1: closed form of the base of the horizontal flow

In the coordinates `y = toE6 π` the horizontal ODE `u' = Σ w_a E_a(u)` is affine, so the base curve of the flow of
`hLift w` is an explicit polynomial of degree `≤ 2` in `(t, w, u₀)` (`abxCFt`). Proof: coordinates `2..5` have constant
derivative, then `1` and `6` have derivative affine in `t`; uniqueness by `IsOpen.is_const_of_deriv_eq_zero`.
-/

open scoped ContDiff Manifold
open Set Filter Topology Bundle Manifold

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Curv RminLip

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- Closed form of the base curve (`u = toE6 π p`, horizontal velocity `w`, time `t`); coordinates `0..5`
(`y¹..y⁶`). -/
noncomputable def abxCFt (P : Params) (w u : E6) (t : ℝ) : E6 :=
  WithLp.toLp 2 ![
    u 0 + t * w 0 / P.LT + (w 2 / P.L3) * (u 1 * t + t ^ 2 * w 1 / (2 * P.L2)) +
      (w 4 / P.L3) * (u 3 * t + t ^ 2 * w 3 / (2 * P.L2)),
    u 1 + t * w 1 / P.L2,
    u 2 + t * w 2 / P.L3,
    u 3 + t * w 3 / P.L2,
    u 4 + t * w 4 / P.L3,
    u 5 + t * w 5 / P.LT + (w 3 / P.L2) * (u 2 * t + t ^ 2 * w 2 / (2 * P.L3)) +
      (w 4 / P.L3) * (u 1 * t + t ^ 2 * w 1 / (2 * P.L2))]

theorem abx_symm_y2 (z : E6) : (toE6.symm z).y2 = z 1 := rfl
theorem abx_symm_y3 (z : E6) : (toE6.symm z).y3 = z 2 := rfl
theorem abx_symm_y4 (z : E6) : (toE6.symm z).y4 = z 3 := rfl

/-- Components of the horizontal vector field `abxF`. -/
theorem abx_abxF_apply (P : Params) (w z : E6) :
    abxF P w z = WithLp.toLp 2 ![
      w 0 / P.LT + w 2 / P.L3 * z 1 + w 4 / P.L3 * z 3,
      w 1 / P.L2,
      w 2 / P.L3,
      w 3 / P.L2,
      w 4 / P.L3,
      w 5 / P.LT + w 3 / P.L2 * z 2 + w 4 / P.L3 * z 1] := by
  ext i
  unfold abxF
  simp only [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, frameVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  fin_cases i <;> simp [abx_symm_y2, abx_symm_y3, abx_symm_y4] <;> ring

/-- Two functions with the same derivative on an open interval differ by a constant. -/
theorem abx_diff_const {J : Set ℝ} (hJ : IsOpen J) (hJc : J.OrdConnected) {f G g : ℝ → ℝ}
    (hf : ∀ t ∈ J, HasDerivAt f (g t) t) (hG : ∀ t ∈ J, HasDerivAt G (g t) t) {t₀ : ℝ} (h0 : t₀ ∈ J) :
    ∀ t ∈ J, f t - G t = f t₀ - G t₀ := by
  intro t ht
  have hd : DifferentiableOn ℝ (fun s => f s - G s) J := fun s hs =>
    ((hf s hs).sub (hG s hs)).differentiableAt.differentiableWithinAt
  exact hJ.is_const_of_deriv_eq_zero hJc.isPreconnected hd (fun s hs => (((hf s hs).sub (hG s hs)).deriv).trans (sub_self _)) ht h0

theorem abx_quad_deriv (a b c s : ℝ) :
    HasDerivAt (fun s : ℝ => a + b * s + c * s ^ 2) (b + 2 * c * s) s := by
  have h := (((hasDerivAt_id' s).const_mul b).const_add a).add ((hasDerivAt_pow 2 s).const_mul c)
  exact h.congr_deriv (by simp; ring)

/-- **Closed form of the base of the horizontal flow.** For every `t` in the flow domain through `p`,
`toE6 (π (flow_t p)) = abxCFt P w (toE6 (π p)) t`. -/
theorem abx_flow_base_cf (I : ConstructionInput) (w : E6) (p : BulkCover I.D) {t : ℝ}
    (ht : (t, p) ∈ TauCeti.flowDomain (hVec I w)) :
    toE6 (bulkProj I.D (TauCeti.flowOf (hVec I w) t p)) = abxCFt I.P w (toE6 (bulkProj I.D p)) t := by
  have hv1 := abx_hVec_smooth1 I w
  set Jt : Set ℝ := {t | (t, p) ∈ TauCeti.flowDomain (hVec I w)} with hJt
  have hJo : IsOpen Jt :=
    (TauCeti.isOpen_flowDomain hv1).preimage (continuous_id.prodMk continuous_const)
  have hJc : Jt.OrdConnected := TauCeti.ordConnected_setOf_mem_flowDomain (hVec I w) p
  have h0 : (0 : ℝ) ∈ Jt := TauCeti.mem_flowDomain_zero hv1 p
  set γ : ℝ → BulkCover I.D := fun s => TauCeti.flowOf (hVec I w) s p with hγdef
  have hγ : IsMIntegralCurveOn (I := 𝓘₇) γ (hVec I w) Jt := TauCeti.isMIntegralCurveOn_flowOf hv1 p
  set u : ℝ → E6 := fun s => toE6 (bulkProj I.D (γ s)) with hudef
  have hd : ∀ s ∈ Jt, HasDerivAt u (abxF I.P w (u s)) s := by
    intro s hs
    have := abx_u_hasDerivAt I w hJo hγ hs
    simpa [abxF, hudef] using this
  have hu0 : u 0 = toE6 (bulkProj I.D p) := by simp [hudef, hγdef]
  have hdi : ∀ i : Fin 6, ∀ s ∈ Jt, HasDerivAt (fun s => u s i) ((abxF I.P w (u s)) i) s :=
    fun i s hs => by
      exact (EuclideanSpace.proj i : E6 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s (hd s hs)
  set z0 := toE6 (bulkProj I.D p) with hz0
  have hP2 := I.P.L2_pos
  have hP3 := I.P.L3_pos
  have hPT := I.P.LT_pos
  have hcomp : ∀ i, ∀ s ∈ Jt, (abxF I.P w (u s)) i = (WithLp.toLp 2 ![
      w 0 / I.P.LT + w 2 / I.P.L3 * u s 1 + w 4 / I.P.L3 * u s 3,
      w 1 / I.P.L2, w 2 / I.P.L3, w 3 / I.P.L2, w 4 / I.P.L3,
      w 5 / I.P.LT + w 3 / I.P.L2 * u s 2 + w 4 / I.P.L3 * u s 1] : E6) i := by
    intro i s _; rw [abx_abxF_apply]
  -- coordinates 1..4 (affine)
  have aff : ∀ (i : Fin 6) (c : ℝ), (∀ s ∈ Jt, (abxF I.P w (u s)) i = c) →
      ∀ s ∈ Jt, u s i = z0 i + s * c := by
    intro i c hc s hs
    have hG : ∀ s ∈ Jt, HasDerivAt (fun s : ℝ => z0 i + s * c) c s := by
      intro s _
      simpa using ((hasDerivAt_id s).mul_const c).const_add (z0 i)
    have := abx_diff_const hJo hJc (fun s hs => by simpa [hc s hs] using hdi i s hs) hG h0 s hs
    have e0 : u 0 i = z0 i := by rw [hu0]
    simp only [e0] at this
    linarith
  have c1 : ∀ s ∈ Jt, u s 1 = z0 1 + s * (w 1 / I.P.L2) :=
    aff 1 _ (fun s _ => by rw [abx_abxF_apply]; rfl)
  have c2 : ∀ s ∈ Jt, u s 2 = z0 2 + s * (w 2 / I.P.L3) :=
    aff 2 _ (fun s _ => by rw [abx_abxF_apply]; rfl)
  have c3 : ∀ s ∈ Jt, u s 3 = z0 3 + s * (w 3 / I.P.L2) :=
    aff 3 _ (fun s _ => by rw [abx_abxF_apply]; rfl)
  have c4 : ∀ s ∈ Jt, u s 4 = z0 4 + s * (w 4 / I.P.L3) :=
    aff 4 _ (fun s _ => by rw [abx_abxF_apply]; rfl)
  -- coordinates 0 and 5 (quadratic)
  have quad : ∀ (i : Fin 6) (a b c : ℝ), a = z0 i →
      (∀ s ∈ Jt, (abxF I.P w (u s)) i = b + 2 * c * s) → ∀ s ∈ Jt, u s i = a + b * s + c * s ^ 2 := by
    intro i a b c ha hc s hs
    have hG : ∀ s ∈ Jt, HasDerivAt (fun s : ℝ => a + b * s + c * s ^ 2) (b + 2 * c * s) s :=
      fun s _ => abx_quad_deriv a b c s
    have := abx_diff_const hJo hJc (fun s hs => by simpa [hc s hs] using hdi i s hs) hG h0 s hs
    have e0 : u 0 i = z0 i := by rw [hu0]
    simp only [e0, ha] at this
    simp at this
    linarith
  have c0 : ∀ s ∈ Jt, u s 0 = z0 0 + (w 0 / I.P.LT + w 2 / I.P.L3 * z0 1 + w 4 / I.P.L3 * z0 3) * s +
      (w 2 * w 1 / (2 * I.P.L3 * I.P.L2) + w 4 * w 3 / (2 * I.P.L3 * I.P.L2)) * s ^ 2 :=
    quad 0 _ _ _ rfl (fun s hs => by
      rw [abx_abxF_apply]
      show w 0 / I.P.LT + w 2 / I.P.L3 * u s 1 + w 4 / I.P.L3 * u s 3 = _
      rw [c1 s hs, c3 s hs]; field_simp; ring)
  have c5 : ∀ s ∈ Jt, u s 5 = z0 5 + (w 5 / I.P.LT + w 3 / I.P.L2 * z0 2 + w 4 / I.P.L3 * z0 1) * s +
      (w 3 * w 2 / (2 * I.P.L2 * I.P.L3) + w 4 * w 1 / (2 * I.P.L3 * I.P.L2)) * s ^ 2 :=
    quad 5 _ _ _ rfl (fun s hs => by
      rw [abx_abxF_apply]
      show w 5 / I.P.LT + w 3 / I.P.L2 * u s 2 + w 4 / I.P.L3 * u s 1 = _
      rw [c2 s hs, c1 s hs]; field_simp; ring)
  have hut : u t = abxCFt I.P w z0 t := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta]; rw [c0 t ht]; simp [abxCFt]; field_simp; ring
    · show u t 1 = _; rw [c1 t ht]; simp [abxCFt]; ring
    · show u t 2 = _; rw [c2 t ht]; simp [abxCFt]; ring
    · show u t 3 = _; rw [c3 t ht]; simp [abxCFt]; ring
    · show u t 4 = _; rw [c4 t ht]; simp [abxCFt]; ring
    · show u t 5 = _; rw [c5 t ht]; simp [abxCFt]; field_simp; ring
  exact hut

/-- The time-one version: `toE6 (π (hFlow w p))` when the flow through `p` exists up to time `1`. -/
theorem abx_hFlow_base_cf (I : ConstructionInput) (w : E6) (p : BulkCover I.D)
    (hdom : ((1 : ℝ), p) ∈ TauCeti.flowDomain (hVec I w)) :
    toE6 (bulkProj I.D (hFlow I w p)) = abxCFt I.P w (toE6 (bulkProj I.D p)) 1 := by
  rw [abx_hFlow_eq]; exact abx_flow_base_cf I w p hdom

/-! ### The chart map on the base: explicit derivative, coframe readings, curvature reading

Interface for the fibre part (`AtlasBulkThetaAux*`): with `w = s • v16 v` (horizontal part of the chart vector, scale `s`),
`π ∘ Φ` is the explicit polynomial `abxBase P s u` (`u = toE6 π p₀`); its derivative is `abxBaseDir`; the coframe readings
are `Φ^*e^a (ξ) = abxE P w η a` (`η = s • v16 ξ`; exponential gauge, independent of `u`), and the curvature reading is
`(π∘Φ)^*F (ξ, ζ) = Σ_{a<b} F_{ab}(y) (Φ^*e^a ∧ Φ^*e^b)(ξ, ζ)` with `F_{ab}(y) = Fval y (E_a, E_b)`. -/

/-- The base map of the chart: `v ↦ toE6 (π (hFlow (s • v16 v) p₀))` in closed form (`u = toE6 π p₀`). -/
noncomputable def abxBase (P : Params) (s : ℝ) (u : E6) (v : E7) : E6 := abxCFt P (s • v16 v) u 1

/-- Directional derivative (at `t = 1`) of `abxCFt P · u 1` at `w` in the direction `η`. -/
noncomputable def abxBaseDir (P : Params) (u w η : E6) : E6 :=
  WithLp.toLp 2 ![
    η 0 / P.LT + (η 2 / P.L3) * (u 1 + w 1 / (2 * P.L2)) + (w 2 / P.L3) * (η 1 / (2 * P.L2)) +
      (η 4 / P.L3) * (u 3 + w 3 / (2 * P.L2)) + (w 4 / P.L3) * (η 3 / (2 * P.L2)),
    η 1 / P.L2, η 2 / P.L3, η 3 / P.L2, η 4 / P.L3,
    η 5 / P.LT + (η 3 / P.L2) * (u 2 + w 2 / (2 * P.L3)) + (w 3 / P.L2) * (η 2 / (2 * P.L3)) +
      (η 4 / P.L3) * (u 1 + w 1 / (2 * P.L2)) + (w 4 / P.L3) * (η 1 / (2 * P.L2))]

/-- The coframe readings `e^a(D(π∘Φ) ξ)` (Lean indices `0..5`), `w = s v_H`, `η = s ξ_H`, `m̃ = L_T/(2L₂L₃)`:
`e¹ = η¹ + m̃(w³η² − w²η³ + w⁵η⁴ − w⁴η⁵)`, `e²..e⁵ = η²..η⁵`, `e⁶ = η⁶ + m̃(w⁵η² − w²η⁵ + w⁴η³ − w³η⁴)` (indices `1..6`). -/
noncomputable def abxE (P : Params) (w η : E6) : Fin 6 → ℝ :=
  ![η 0 + Scales.mt P * (w 2 * η 1 - w 1 * η 2 + w 4 * η 3 - w 3 * η 4),
    η 1, η 2, η 3, η 4,
    η 5 + Scales.mt P * (w 3 * η 2 - w 2 * η 3 + w 4 * η 1 - w 1 * η 4)]

theorem abx_cf_contDiff (P : Params) (u : E6) : ContDiff ℝ ⊤ (fun w : E6 => abxCFt P w u 1) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [abxCFt] <;> fun_prop

/-- Line derivative of a differentiable map into `E6` from a polynomial coordinate. -/
theorem abx_dir_comp {F : E6 → E6} {w : E6} (hF : DifferentiableAt ℝ F w) (η : E6) (i : Fin 6) (a b c : ℝ)
    (h : ∀ τ : ℝ, F (w + τ • η) i = a + b * τ + c * τ ^ 2) : fderiv ℝ F w η i = b := by
  have hl : HasDerivAt (fun τ : ℝ => w + τ • η) η 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const η).const_add w
  have hF' : HasFDerivAt F (fderiv ℝ F w) ((fun τ : ℝ => w + τ • η) 0) := by simpa using hF.hasFDerivAt
  have h1 := hF'.comp_hasDerivAt (0 : ℝ) hl
  have h2 : HasDerivAt (fun τ : ℝ => F (w + τ • η) i) (fderiv ℝ F w η i) 0 :=
    (EuclideanSpace.proj i : E6 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have h3 : HasDerivAt (fun τ : ℝ => F (w + τ • η) i) b 0 := by
    have := abx_quad_deriv a b c 0
    simp only [mul_zero, add_zero] at this
    exact this.congr_of_eventuallyEq (Eventually.of_forall fun τ => h τ)
  exact h2.unique h3

theorem abx_cf_fderiv (P : Params) (u w η : E6) :
    fderiv ℝ (fun w : E6 => abxCFt P w u 1) w η = abxBaseDir P u w η := by
  have hd : DifferentiableAt ℝ (fun w : E6 => abxCFt P w u 1) w :=
    ((abx_cf_contDiff P u).differentiable (by simp)) w
  have hP2 := P.L2_pos
  have hP3 := P.L3_pos
  have hPT := P.LT_pos
  ext i
  fin_cases i
  · refine (abx_dir_comp hd η 0 (u 0 + w 0 / P.LT + (w 2 / P.L3) * (u 1 + w 1 / (2 * P.L2)) +
      (w 4 / P.L3) * (u 3 + w 3 / (2 * P.L2)))
      (η 0 / P.LT + (η 2 / P.L3) * (u 1 + w 1 / (2 * P.L2)) + (w 2 / P.L3) * (η 1 / (2 * P.L2)) +
        (η 4 / P.L3) * (u 3 + w 3 / (2 * P.L2)) + (w 4 / P.L3) * (η 3 / (2 * P.L2)) - 0)
      (η 2 * η 1 / (2 * P.L3 * P.L2) + η 4 * η 3 / (2 * P.L3 * P.L2)) ?_).trans ?_
    · intro τ; simp [abxCFt]; field_simp; ring
    · simp [abxBaseDir]
  · refine (abx_dir_comp hd η 1 (u 1 + w 1 / P.L2) (η 1 / P.L2) 0 ?_).trans ?_
    · intro τ; simp [abxCFt]; field_simp; ring
    · simp [abxBaseDir]
  · refine (abx_dir_comp hd η 2 (u 2 + w 2 / P.L3) (η 2 / P.L3) 0 ?_).trans ?_
    · intro τ; simp [abxCFt]; field_simp; ring
    · simp [abxBaseDir]
  · refine (abx_dir_comp hd η 3 (u 3 + w 3 / P.L2) (η 3 / P.L2) 0 ?_).trans ?_
    · intro τ; simp [abxCFt]; field_simp; ring
    · simp [abxBaseDir]
  · refine (abx_dir_comp hd η 4 (u 4 + w 4 / P.L3) (η 4 / P.L3) 0 ?_).trans ?_
    · intro τ; simp [abxCFt]; field_simp; ring
    · simp [abxBaseDir]
  · refine (abx_dir_comp hd η 5 (u 5 + w 5 / P.LT + (w 3 / P.L2) * (u 2 + w 2 / (2 * P.L3)) +
      (w 4 / P.L3) * (u 1 + w 1 / (2 * P.L2)))
      (η 5 / P.LT + (η 3 / P.L2) * (u 2 + w 2 / (2 * P.L3)) + (w 3 / P.L2) * (η 2 / (2 * P.L3)) +
        (η 4 / P.L3) * (u 1 + w 1 / (2 * P.L2)) + (w 4 / P.L3) * (η 1 / (2 * P.L2)))
      (η 3 * η 2 / (2 * P.L2 * P.L3) + η 4 * η 1 / (2 * P.L3 * P.L2)) ?_).trans ?_
    · intro τ; simp [abxCFt]; field_simp; ring
    · simp [abxBaseDir]

/-- `v16` as a continuous linear map. -/
noncomputable def abxV16 : E7 →L[ℝ] E6 :=
  LinearMap.toContinuousLinearMap
    { toFun := v16
      map_add' := fun x y => by ext i; simp [v16]
      map_smul' := fun c x => by ext i; simp [v16] }

theorem abxV16_apply (v : E7) : abxV16 v = v16 v := rfl

/-- The base map of the chart is smooth, and its derivative is `abxBaseDir`. -/
theorem abx_base_hasFDerivAt (P : Params) (s : ℝ) (u : E6) (v : E7) :
    DifferentiableAt ℝ (abxBase P s u) v ∧
      ∀ ξ : E7, fderiv ℝ (abxBase P s u) v ξ = abxBaseDir P u (s • v16 v) (s • v16 ξ) := by
  have hd : ∀ w, DifferentiableAt ℝ (fun w : E6 => abxCFt P w u 1) w := fun w =>
    ((abx_cf_contDiff P u).differentiable (by simp)) w
  have hl : HasFDerivAt (fun v : E7 => s • v16 v) (s • abxV16) v := (s • abxV16).hasFDerivAt
  have hc := (hd (s • v16 v)).hasFDerivAt.comp v hl
  refine ⟨hc.differentiableAt, fun ξ => ?_⟩
  have : fderiv ℝ (abxBase P s u) v = (fderiv ℝ (fun w : E6 => abxCFt P w u 1) (s • v16 v)).comp (s • abxV16) :=
    hc.fderiv
  rw [this]
  simpa [abxV16_apply] using abx_cf_fderiv P u (s • v16 v) (s • v16 ξ)

/-- **Coframe readings.** `Φ^*e^a = abxE`, with `y = toE6.symm (abxBase …)` the base point. -/
theorem abx_base_coframe (P : Params) (s : ℝ) (u : E6) (v ξ : E7) (a : Fin 6) :
    eLin P (toE6.symm (abxBase P s u v)) a (fderiv ℝ (abxBase P s u) v ξ) =
      abxE P (s • v16 v) (s • v16 ξ) a := by
  rw [(abx_base_hasFDerivAt P s u v).2]
  have hP2 := P.L2_pos
  have hP3 := P.L3_pos
  have hPT := P.LT_pos
  have hm : Scales.mt P = P.LT / (2 * P.L2 * P.L3) := rfl
  fin_cases a <;>
    simp [eLin, etaLin, dy, abxBase, abxCFt, abxBaseDir, abxE, abx_symm_y2, abx_symm_y3, abx_symm_y4, hm] <;>
    field_simp <;> ring

theorem abx_sum_anti (Om : Fin 6 → Fin 6 → ℝ) (x y : Fin 6 → ℝ) (h0 : ∀ a, Om a a = 0)
    (h1 : ∀ a b, Om b a = -Om a b) :
    ∑ a : Fin 6, ∑ b : Fin 6, x a * y b * Om a b =
      ∑ a : Fin 6, ∑ b : Fin 6, if a < b then Om a b * (x a * y b - x b * y a) else 0 := by
  have h10 := h1 0 1
  have h20 := h1 0 2
  have h21 := h1 1 2
  have h30 := h1 0 3
  have h31 := h1 1 3
  have h32 := h1 2 3
  have h40 := h1 0 4
  have h41 := h1 1 4
  have h42 := h1 2 4
  have h43 := h1 3 4
  have h50 := h1 0 5
  have h51 := h1 1 5
  have h52 := h1 2 5
  have h53 := h1 3 5
  have h54 := h1 4 5
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [h0, h10, h20, h21, h30, h31, h32, h40, h41, h42, h43, h50, h51, h52, h53, h54]
  ring

/-- the frame expansion of a vector -/
theorem abx_vec_frame (P : Params) (y : H) (X : E6) : X = ∑ a : Fin 6, eLin P y a X • frameVec P y a := by
  have h : ∀ i, eLin P y i (X - ∑ a : Fin 6, eLin P y a X • frameVec P y a) = 0 := by
    intro i
    rw [map_sub, map_sum]
    simp [eLin_frameVec]
  exact sub_eq_zero.1 (BulkTorsion.bt_eLin_inj P y _ h)

/-- Frame expansion of a 2-form: `om(X, Y) = Σ_{a<b} om(E_a, E_b) (e^a(X) e^b(Y) − e^a(Y) e^b(X))`. -/
theorem abx_alt2_frame (P : Params) (y : H) (om : E6 [⋀^Fin 2]→L[ℝ] ℝ) (X Y : E6) :
    om ![X, Y] = ∑ a : Fin 6, ∑ b : Fin 6, if a < b then
      om ![frameVec P y a, frameVec P y b] *
        (eLin P y a X * eLin P y b Y - eLin P y a Y * eLin P y b X) else 0 := by
  have hu : ∀ X Y Z : E6, Function.update ![X, Y] 0 Z = ![Z, Y] := fun X Y Z => by
    ext i; fin_cases i <;> simp
  have hv : ∀ X Y Z : E6, Function.update ![X, Y] 1 Z = ![X, Z] := fun X Y Z => by
    ext i; fin_cases i <;> simp
  have add1 : ∀ X X' Y : E6, om ![X + X', Y] = om ![X, Y] + om ![X', Y] := fun X X' Y => by
    have := om.toMultilinearMap.map_update_add ![X, Y] 0 X X'
    simpa [hu] using this
  have smul1 : ∀ (c : ℝ) (X Y : E6), om ![c • X, Y] = c * om ![X, Y] := fun c X Y => by
    have := om.toMultilinearMap.map_update_smul ![X, Y] 0 c X
    simpa [hu] using this
  have add2 : ∀ X Y Y' : E6, om ![X, Y + Y'] = om ![X, Y] + om ![X, Y'] := fun X Y Y' => by
    have := om.toMultilinearMap.map_update_add ![X, Y] 1 Y Y'
    simpa [hv] using this
  have smul2 : ∀ (c : ℝ) (X Y : E6), om ![X, c • Y] = c * om ![X, Y] := fun c X Y => by
    have := om.toMultilinearMap.map_update_smul ![X, Y] 1 c Y
    simpa [hv] using this
  let T1 : E6 → E6 →ₗ[ℝ] ℝ := fun Y => ⟨⟨fun X => om ![X, Y], fun X X' => add1 X X' Y⟩,
    fun c X => by simpa using smul1 c X Y⟩
  let T2 : E6 → E6 →ₗ[ℝ] ℝ := fun X => ⟨⟨fun Y => om ![X, Y], fun Y Y' => add2 X Y Y'⟩,
    fun c Y => by simpa using smul2 c X Y⟩
  have hA : ∀ X Y : E6, om ![X, Y] = ∑ a : Fin 6, eLin P y a X * om ![frameVec P y a, Y] := by
    intro X Y
    have h := congrArg (T1 Y) (abx_vec_frame P y X)
    rw [map_sum] at h
    simp only [map_smul, smul_eq_mul] at h
    exact h
  have hB : ∀ X Y : E6, om ![X, Y] = ∑ b : Fin 6, eLin P y b Y * om ![X, frameVec P y b] := by
    intro X Y
    have h := congrArg (T2 X) (abx_vec_frame P y Y)
    rw [map_sum] at h
    simp only [map_smul, smul_eq_mul] at h
    exact h
  have hXY : om ![X, Y] = ∑ a : Fin 6, ∑ b : Fin 6, eLin P y a X * eLin P y b Y *
      om ![frameVec P y a, frameVec P y b] := by
    rw [hA X Y]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hB (frameVec P y a) Y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [hXY]
  refine (abx_sum_anti (fun a b => om ![frameVec P y a, frameVec P y b]) (fun a => eLin P y a X)
    (fun b => eLin P y b Y) (fun a => ?_) (fun a b => ?_)).trans ?_
  · exact om.map_eq_zero_of_eq ![frameVec P y a, frameVec P y a] (i := 0) (j := 1) (by simp) (by decide)
  · have := om.map_swap ![frameVec P y a, frameVec P y b] (i := 0) (j := 1) (by decide)
    have e : (![frameVec P y a, frameVec P y b] ∘ Equiv.swap (0 : Fin 2) 1) = ![frameVec P y b, frameVec P y a] := by
      ext k; fin_cases k <;> simp
    rw [e] at this
    simpa using this
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · ring
    · rfl

/-- **Curvature reading `(π∘Φ)^*F`** in the shape needed for the radial integral of `Φ^*θ̃`: with
`y = toE6.symm (abxBase P s u v)`, `Fab a b = Fval I y (E_a, E_b)` and the explicit coframe readings `abxE`,
`Fval I y ![D ξ, D ζ] = Σ_{a<b} Fab (abxE a ξ · abxE b ζ − abxE a ζ · abxE b ξ)`. -/
theorem abx_base_Fpull (I : ConstructionInput) (s : ℝ) (u : E6) (v ξ ζ : E7) :
    BulkTorsion.Fval I (toE6.symm (abxBase I.P s u v))
        ![fderiv ℝ (abxBase I.P s u) v ξ, fderiv ℝ (abxBase I.P s u) v ζ] =
      ∑ a : Fin 6, ∑ b : Fin 6, if a < b then
        BulkTorsion.Fval I (toE6.symm (abxBase I.P s u v))
            ![frameVec I.P (toE6.symm (abxBase I.P s u v)) a, frameVec I.P (toE6.symm (abxBase I.P s u v)) b] *
          (abxE I.P (s • v16 v) (s • v16 ξ) a * abxE I.P (s • v16 v) (s • v16 ζ) b -
            abxE I.P (s • v16 v) (s • v16 ζ) a * abxE I.P (s • v16 v) (s • v16 ξ) b) else 0 := by
  rw [abx_alt2_frame I.P (toE6.symm (abxBase I.P s u v)) (BulkTorsion.Fval I (toE6.symm (abxBase I.P s u v)))]
  simp only [abx_base_coframe]

/-- The base of the chart map `Φ = bulkChartUp` is `abxBase` (when the flow exists up to time `1`). -/
theorem abx_chartUp_base (I : ConstructionInput) (p₀ : BulkCover I.D) (s : ℝ) (v : E7)
    (hdom : ((1 : ℝ), p₀) ∈ TauCeti.flowDomain (hVec I (s • v16 v))) :
    toE6 (bulkProj I.D (bulkChartUp I p₀ s v)) = abxBase I.P s (toE6 (bulkProj I.D p₀)) v := by
  have h : bulkProj I.D (bulkChartUp I p₀ s v) = bulkProj I.D (hFlow I (s • v16 v) p₀) := by
    unfold bulkChartUp rotB bulkProj
    simp only [I.D.proj_rot]
  rw [h, abx_hFlow_base_cf I _ p₀ hdom]
  rfl

end Approx
end EinsteinSmallDiameter
