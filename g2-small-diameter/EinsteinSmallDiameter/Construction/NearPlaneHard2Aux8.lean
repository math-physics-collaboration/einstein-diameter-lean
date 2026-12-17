import EinsteinSmallDiameter.Construction.NearPlaneHard2Aux7

/-!
# Stage H5: the bulk chart is `dbl(Ψ, Ψ')` up to ONE constant rotation

* `nph8_rot_eq`, `nph8_glue_rot`: two maps into a bundle that are locally related by a rotation, with a locally varying angle, are globally
  related by one rotation on an open preconnected set (clopen argument; no continuity of the maps needed, only freeness of `rot`).
* `nph8_curve_deriv`, `nph8_curve_theta_smul`: derivatives of curves.
* `nph8_curve_relation`: along a smooth curve in the tube, `C.lift = rot_c dbl(Ψ, Ψ')` with a constant `c` (`dbl_theta`, `nph_unique_gen`).
* `nph8_segment`, `nph8_local`, `nph4_chart_eq_dbl`: segments in balls, then the whole tube (`tubeDom_isPreconnected`).
-/

open scoped ContDiff Manifold
open Topology ComplexConjugate
namespace EinsteinSmallDiameter.Construction.PrequantumCert
open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction AHEndModel
namespace NPH4

variable {G : Type} [Group G] {act : G →* Equiv.Perm HcircOpens} {w : G →* ℤˣ}

/-- If `rot a p = rot b p` then `rot a = rot b` (freeness of `rot`). -/
theorem nph8_rot_eq {P : Params} {F' : Form2} (D : GDat P F' G act w) {a b : ℝ} {p : D.P}
    (h : D.rot a p = D.rot b p) : D.rot a = D.rot b := by
  have h1 : D.rot (a - b) (D.rot b p) = D.rot b p := by
    rw [← D.rot_add, sub_add_cancel]; exact h
  obtain ⟨n, hn⟩ := D.rot_free (a - b) _ h1
  have hab : a = 2 * Real.pi * n + b := by linarith
  funext x
  rw [hab, D.rot_add]
  exact NPDiv.rot_int' (npdForgetG D) n _

/-- Gluing of local rotation relations on an open preconnected set. -/
theorem nph8_glue_rot {P : Params} {F' : Form2} (D : GDat P F' G act w) {X : Type} [TopologicalSpace X]
    {V : Set X} (hVo : IsOpen V) (hVc : IsPreconnected V) (F K : X → D.P)
    (hproj : ∀ q ∈ V, D.proj (K q) = D.proj (F q))
    (hloc : ∀ q₁ ∈ V, ∃ U ∈ 𝓝 q₁, U ⊆ V ∧ ∃ c : ℝ, ∀ q ∈ U, K q = D.rot c (F q)) :
    ∃ c : ℝ, ∀ q ∈ V, K q = D.rot c (F q) := by
  classical
  rcases V.eq_empty_or_nonempty with hE | ⟨q0, hq0⟩
  · exact ⟨0, by simp [hE]⟩
  obtain ⟨c0, hc0⟩ := D.fibre_orbit (F q0) (K q0) (hproj q0 hq0).symm
  let A' : Set X := {q | q ∈ V ∧ K q = D.rot c0 (F q)}
  let B' : Set X := {q | q ∈ V ∧ K q ≠ D.rot c0 (F q)}
  have hAo : IsOpen A' := by
    rw [isOpen_iff_mem_nhds]
    rintro q1 ⟨hq1, hq1g⟩
    obtain ⟨U, hU, hUV, c, hc⟩ := hloc q1 hq1
    have hr : D.rot c = D.rot c0 := nph8_rot_eq D ((hc q1 (mem_of_mem_nhds hU)).symm.trans hq1g)
    filter_upwards [hU] with q hq
    exact ⟨hUV hq, by rw [hc q hq, hr]⟩
  have hBo : IsOpen B' := by
    rw [isOpen_iff_mem_nhds]
    rintro q1 ⟨hq1, hq1g⟩
    obtain ⟨U, hU, hUV, c, hc⟩ := hloc q1 hq1
    filter_upwards [hU] with q hq
    refine ⟨hUV hq, fun hqg => hq1g ?_⟩
    have hr : D.rot c = D.rot c0 := nph8_rot_eq D ((hc q hq).symm.trans hqg)
    rw [hc q1 (mem_of_mem_nhds hU), hr]
  have hsub : V ⊆ A' ∪ B' := by
    intro q hq
    by_cases h : K q = D.rot c0 (F q)
    · exact Or.inl ⟨hq, h⟩
    · exact Or.inr ⟨hq, h⟩
  have hdis : Disjoint A' B' := by
    rw [Set.disjoint_left]
    rintro q ⟨-, h1⟩ ⟨-, h2⟩
    exact h2 h1
  have hAs : V ⊆ A' :=
    hVc.subset_left_of_subset_union hAo hBo hdis hsub ⟨q0, hq0, hq0, hc0⟩
  exact ⟨c0, fun q hq => (hAs hq).2⟩

/-- derivative of a composite with a smooth curve. -/
theorem nph8_curve_deriv {P : Params} {F' : Form2} (D : GDat P F' G act w) {V : Set (E3 × C2)} (hV : IsOpen V)
    {F : E3 × C2 → D.P} (hF : ContMDiffOn 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) ∞ F V) {σ : ℝ → E3 × C2} (hσ : ContDiff ℝ ∞ σ)
    (hσV : ∀ t, σ t ∈ V) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) (fun t => F (σ t)) t (1 : ℝ) =
      mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) F (σ t) (fderiv ℝ σ t (1 : ℝ)) := by
  have hF' : MDifferentiableAt 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) F (σ t) :=
    (hF.contMDiffAt (hV.mem_nhds (hσV t))).mdifferentiableAt (by simp)
  have hσ' : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E3 × C2) σ t :=
    ((contMDiff_iff_contDiff.2 hσ) t).mdifferentiableAt (by simp)
  have := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E3 × C2)) (I'' := 𝓘(ℝ, E7)) t hF' hσ'
  rw [mfderiv_eq_fderiv] at this
  exact congrArg (fun T => T (1 : ℝ)) this

/-- `θ` of the derivative of a curve is linear in the tangent vector of the parameter. -/
theorem nph8_curve_theta_smul {P : Params} {F' : Form2} (D : GDat P F' G act w) (c : ℝ → D.P) (t v : ℝ) :
    D.θ.val (c t) ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) c t v] =
      v * D.θ.val (c t) ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) c t (1 : ℝ)] := by
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) c t v = v • mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) c t (1 : ℝ) := by
    have := map_smul (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) c t) v (1 : ℝ)
    rwa [smul_eq_mul, mul_one] at this
  rw [h1]
  exact NPDT.theta_smul (npdForgetG D) (c t) v _

/-- the connection of the doubled chart: `ω_{1/2} − (−ω_{1/2}) = ω_1`. -/
theorem nph8_omega_double (P : Params) (A : E3 × E3 → (E3 × E3 →L[ℝ] ℝ)) (q v : E3 × C2) :
    nphOmegaK P (1 / 2 : ℝ) ((1 / 2 : ℝ) • A) q v - - nphOmegaK P (1 / 2 : ℝ) ((1 / 2 : ℝ) • A) q v =
      P.gs * theta q.2 v.2 + A (q.1, P.gs • Xt q.2) (v.1, P.gs • fderiv ℝ Xt q.2 v.2) := by
  unfold nphOmegaK
  simp only [smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Along a smooth curve in the tube, `C.lift = rot_c dbl(Ψ, Ψ')` with a constant `c`. -/
theorem nph8_curve_relation (P : Params) {half F' : Form2} (DB : DoubledBulk P half F') (C : PreChart P DB.D) (Fm : Fam)
    (hodd : ∀ (n X : E3) (w : E3 × E3), ‖X‖ < P.r1 → C.A Fm (n, -X) (w.1, -w.2) = - C.A Fm (n, X) w)
    {Ψ : E3 × C2 → DB.D₂.P} (hΨ : LSol P (1 / 2 : ℝ) DB.D₂ ((1 / 2 : ℝ) • C.A Fm) Fm (tubeDom P) Ψ)
    (gF : Pihat) (hwF : wPihat gF = -1)
    (hgF : ∀ n X : E3, gF.1 (chartF P Fm n X) = chartF P Fm n (-X)) (π₀ : Pi) (hπ₀ : piHat π₀ = gF * sigmaHat)
    {σ : ℝ → E3 × C2} (hσ : ContDiff ℝ ∞ σ) (hσt : ∀ t, σ t ∈ tubeDom P) :
    ∃ c : ℝ, ∀ t, C.lift Fm (σ t) =
      DB.D.rot c (DB.dbl (Ψ (σ t)) (DB.D₂.lift π₀⁻¹ (Ψ ((σ t).1, Jq (σ t).2)))) := by
  have hS := npd_isOpen_tubeDom P
  have hodd2 : ∀ (n X : E3) (w : E3 × E3), ‖X‖ < P.r1 →
      ((1 / 2 : ℝ) • C.A Fm) (n, -X) (w.1, -w.2) = - ((1 / 2 : ℝ) • C.A Fm) (n, X) w := by
    intro n X w hX
    simp only [smul_apply, Pi.smul_apply, smul_eq_mul, hodd n X w hX]
    ring
  obtain ⟨hΨ'sm, hΨ'θ⟩ := nph4_second_theta P DB.D₂ Fm hΨ hodd2 π₀
  have hσm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E3 × C2) ∞ σ := contMDiff_iff_contDiff.2 hσ
  let γ₁ : ℝ → DB.D₂.P := fun t => Ψ (σ t)
  let γ₂ : ℝ → DB.D₂.P := fun t => DB.D₂.lift π₀⁻¹ (Ψ ((σ t).1, Jq (σ t).2))
  have hγ₁ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) ∞ γ₁ := hΨ.1.comp_contMDiff hσm hσt
  have hγ₂ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) ∞ γ₂ := hΨ'sm.comp_contMDiff hσm hσt
  have hcompat : ∀ t, DblCompat DB.D₂ (γ₁ t) (γ₂ t) := fun t =>
    nph4_second_proj P DB.D₂ Fm hΨ gF hwF hgF π₀ hπ₀ (hσt t)
  obtain ⟨hfs, hfθ⟩ := DB.dbl_theta γ₁ γ₂ hγ₁ hγ₂ hcompat
  have hgs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) ∞ (fun t => C.lift Fm (σ t)) :=
    (C.lift_smooth Fm).comp_contMDiff hσm hσt
  have hp : ∀ t ∈ (Set.univ : Set ℝ), DB.D.proj (C.lift Fm (σ t)) = DB.D.proj (DB.dbl (γ₁ t) (γ₂ t)) := by
    intro t _
    apply Subtype.ext
    rw [DB.dbl_proj _ _ (hcompat t), C.lift_proj Fm _ (hσt t), hΨ.2.1 _ (hσt t)]
    rfl
  have hθ : ∀ t ∈ (Set.univ : Set ℝ), ∀ v : ℝ,
      DB.D.θ.val (C.lift Fm (σ t)) ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) (fun t => C.lift Fm (σ t)) t v] =
        DB.D.θ.val (DB.dbl (γ₁ t) (γ₂ t)) ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) (fun t => DB.dbl (γ₁ t) (γ₂ t)) t v] := by
    intro t _ v
    rw [nph8_curve_theta_smul DB.D (fun t => C.lift Fm (σ t)) t v,
      nph8_curve_theta_smul DB.D (fun t => DB.dbl (γ₁ t) (γ₂ t)) t v, hfθ t, nph8_curve_deriv DB.D hS (C.lift_smooth Fm) hσ hσt t,
      C.lift_theta Fm _ (hσt t)]
    have e1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) γ₁ t (1 : ℝ) =
        mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) Ψ (σ t) (fderiv ℝ σ t (1 : ℝ)) := nph8_curve_deriv DB.D₂ hS hΨ.1 hσ hσt t
    have e2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) γ₂ t (1 : ℝ) =
        mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (fun q : E3 × C2 => DB.D₂.lift π₀⁻¹ (Ψ (q.1, Jq q.2))) (σ t)
          (fderiv ℝ σ t (1 : ℝ)) := nph8_curve_deriv DB.D₂ hS hΨ'sm hσ hσt t
    rw [e1, e2, hΨ.2.2 _ (hσt t), hΨ'θ _ (hσt t), nph8_omega_double]
  obtain ⟨c, hc⟩ := nph_unique_gen P DB.D isOpen_univ isPreconnected_univ hfs.contMDiffOn hgs.contMDiffOn hp hθ
  exact ⟨c, fun t => hc t trivial⟩

/-- On a convex subset `S` of the tube, one constant for all pairs of points of `S` (segments). -/
theorem nph8_segment (P : Params) {half F' : Form2} (DB : DoubledBulk P half F') (C : PreChart P DB.D) (Fm : Fam)
    (hodd : ∀ (n X : E3) (w : E3 × E3), ‖X‖ < P.r1 → C.A Fm (n, -X) (w.1, -w.2) = - C.A Fm (n, X) w)
    {Ψ : E3 × C2 → DB.D₂.P} (hΨ : LSol P (1 / 2 : ℝ) DB.D₂ ((1 / 2 : ℝ) • C.A Fm) Fm (tubeDom P) Ψ)
    (gF : Pihat) (hwF : wPihat gF = -1)
    (hgF : ∀ n X : E3, gF.1 (chartF P Fm n X) = chartF P Fm n (-X)) (π₀ : Pi) (hπ₀ : piHat π₀ = gF * sigmaHat)
    {S : Set (E3 × C2)} (hSc : Convex ℝ S) (hSt : S ⊆ tubeDom P) {q₁ q : E3 × C2} (h1 : q₁ ∈ S) (h2 : q ∈ S) :
    ∃ c : ℝ, C.lift Fm q₁ = DB.D.rot c (DB.dbl (Ψ q₁) (DB.D₂.lift π₀⁻¹ (Ψ (q₁.1, Jq q₁.2)))) ∧
      C.lift Fm q = DB.D.rot c (DB.dbl (Ψ q) (DB.D₂.lift π₀⁻¹ (Ψ (q.1, Jq q.2)))) := by
  let φ : ℝ → ℝ := fun t => Real.sin t ^ 2
  have hφ : ContDiff ℝ ∞ φ := Real.contDiff_sin.pow 2
  let σ : ℝ → E3 × C2 := fun t => q₁ + φ t • (q - q₁)
  have hσ : ContDiff ℝ ∞ σ := contDiff_const.add (hφ.smul contDiff_const)
  have hσS : ∀ t, σ t ∈ S := fun t =>
    hSc.add_smul_sub_mem h1 h2 ⟨sq_nonneg _, Real.sin_sq_le_one t⟩
  obtain ⟨c, hc⟩ := nph8_curve_relation P DB C Fm hodd hΨ gF hwF hgF π₀ hπ₀ hσ (fun t => hSt (hσS t))
  have e0 : σ 0 = q₁ := by simp [σ, φ]
  have e1 : σ (Real.pi / 2) = q := by simp [σ, φ]
  refine ⟨c, ?_, ?_⟩
  · have := hc 0
    rwa [e0] at this
  · have := hc (Real.pi / 2)
    rwa [e1] at this

/-- **H5.** `C.lift = rot_{τ₀} dbl(Ψ, Ψ')` on the whole tube with ONE constant `τ₀`. -/
theorem nph4_chart_eq_dbl (P : Params) {half F' : Form2} (DB : DoubledBulk P half F') (C : PreChart P DB.D) (Fm : Fam)
    (hodd : ∀ (n X : E3) (w : E3 × E3), ‖X‖ < P.r1 → C.A Fm (n, -X) (w.1, -w.2) = - C.A Fm (n, X) w)
    {Ψ : E3 × C2 → DB.D₂.P} (hΨ : LSol P (1 / 2 : ℝ) DB.D₂ ((1 / 2 : ℝ) • C.A Fm) Fm (tubeDom P) Ψ)
    (gF : Pihat) (hwF : wPihat gF = -1)
    (hgF : ∀ n X : E3, gF.1 (chartF P Fm n X) = chartF P Fm n (-X)) (π₀ : Pi) (hπ₀ : piHat π₀ = gF * sigmaHat) :
    ∃ τ₀ : ℝ, ∀ q ∈ tubeDom P, C.lift Fm q =
      DB.D.rot τ₀ (DB.dbl (Ψ q) (DB.D₂.lift π₀⁻¹ (Ψ (q.1, Jq q.2)))) := by
  have hS := npd_isOpen_tubeDom P
  refine nph8_glue_rot DB.D hS (tubeDom_isPreconnected P) (fun q => DB.dbl (Ψ q) (DB.D₂.lift π₀⁻¹ (Ψ (q.1, Jq q.2))))
    (fun q => C.lift Fm q) (fun q hq => ?_) (fun q₁ hq₁ => ?_)
  · apply Subtype.ext
    rw [DB.dbl_proj _ _ (nph4_second_proj P DB.D₂ Fm hΨ gF hwF hgF π₀ hπ₀ hq), C.lift_proj Fm _ hq, hΨ.2.1 _ hq]
    rfl
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hS q₁ hq₁
    refine ⟨Metric.ball q₁ ε, Metric.ball_mem_nhds q₁ hε, hball, ?_⟩
    obtain ⟨c, hc1, -⟩ := nph8_segment P DB C Fm hodd hΨ gF hwF hgF π₀ hπ₀ (convex_ball q₁ ε) hball
      (Metric.mem_ball_self hε) (Metric.mem_ball_self hε)
    refine ⟨c, fun q hq => ?_⟩
    obtain ⟨c', hc1', hc2'⟩ := nph8_segment P DB C Fm hodd hΨ gF hwF hgF π₀ hπ₀ (convex_ball q₁ ε) hball
      (Metric.mem_ball_self hε) hq
    have hr : DB.D.rot c' = DB.D.rot c := nph8_rot_eq DB.D (hc1'.symm.trans hc1)
    rw [hc2', hr]

end NPH4
end EinsteinSmallDiameter.Construction.PrequantumCert
