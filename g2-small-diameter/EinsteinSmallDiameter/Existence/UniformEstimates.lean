import EinsteinSmallDiameter.Existence.BlowupSelect
import EinsteinSmallDiameter.Existence.BlowupCorePassing
import EinsteinSmallDiameter.Existence.PackageSpaces
import EinsteinSmallDiameter.Existence.GenericArzela
import EinsteinSmallDiameter.Existence.GenericLayerCake
import EinsteinSmallDiameter.Existence.UniformEstimatesAux1
import EinsteinSmallDiameter.Existence.BlowupReadingsAuxC7
import EinsteinSmallDiameter.Existence.BlowupEquation
import EinsteinSmallDiameter.Existence.BlowupKernelAsm
import EinsteinSmallDiameter.Existence.BlowupDeletedSteps
import EinsteinSmallDiameter.Existence.BlowupPairPassing

/-!
# Block U: passing to the limit and the uniform estimates for three-forms and gauge pairs, from the threshold form of the models assumption

The hypotheses `L2Hyps` (with the field `models` in threshold
form) and `AtlasTransitions` are in `BlowupHyps.lean`; the model selection is
`select_models` (`BlowupSelect.lean`), the limits of deleted sets are in `BlowupDeleted.lean`.

Lemmas: `half_full_comparison` (with a `C¹` hypothesis), `lem_passing_flat`, `lem_passing_core`
(restated on blow-up sequences `FlatSeq`/`CoreSeq` and forms `ContraForms`), `thm_ED`, `thm_Eg`
(consumed by `PackageFields.lean`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set MeasureTheory

namespace EinsteinSmallDiameter
namespace Existence

open Models Construction

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

/-- **Half-ball / full-ball comparison.** With (A5): `‖u‖_{C^{j,α}_{δ;m}} ≤ C ‖u‖` measured on
the half balls `B_{c₀/2}`, `C = C(C_T, r₁, c₀, j, α, k)`, for `j ≤ 1` and `C¹` forms `u`.
(The hypothesis `IsSmoothForm 𝓘₇ 1 u` is needed: for arbitrary rough forms the
derivatives in `holderENormOn` have junk values and the chain rule below fails. The only caller,
`thm_ED`, has it.)
Proof: a point `p` of `B_{c₀}` is covered by `τ⁻¹(B_{c₀/2})` of the chart at `Φ_x(p)` (`H.trans`); the
readings are related by pull-back by `τ` (chain rule, `holderENormOn_one_comp`), with the factor
`(ρ(x)/ρ(Φ_x p))^k ≤ 2^k` (`rho_compare`) and the weights within a factor `2^{|δ|}`, `ρ^m` within
`2^{|m|}`; pairs at distance `≥ r₁` are handled by the sup bound (`2 sup|Du| r₁^{-α}|a−b|^α`).
Proved as `half_full_core` (`BlowupReadingsAuxC7.lean`): (A5) with its `C²` clause,
`pullAlt_comp_holder_bound'` at level 1, `brc_comp0` at level 0, patching of the local estimates. -/
theorem half_full_comparison (H : L2Hyps D α δ) {k : ℕ} (j m : ℕ) (hj : j ≤ 1) :
    ∃ C : ℝ≥0, ∀ i (u : TauCeti.RoughForm 𝓘₇ (D i).M ℝ k), TauCeti.IsSmoothForm 𝓘₇ 1 u →
      (H.G.atlas i).weightedNorm j δ m u ≤ C * (H.G.atlas i).weightedNormOn (H.G.c₀ / 2) j δ m u :=
  half_full_core H j m hj

/-- Local uniform convergence passes to subsequences (helper of `lem_passing_flat`). -/
theorem lpf_tlu_comp {F : ℕ → E7 → ℝ} {f : E7 → ℝ} (h : TendstoLocallyUniformly F f atTop)
    (ψ : ℕ → ℕ) (hψ : Tendsto ψ atTop atTop) :
    TendstoLocallyUniformly (fun n => F (ψ n)) f atTop := by
  intro u hu x
  obtain ⟨t, ht, h'⟩ := h u hu x
  exact ⟨t, ht, hψ.eventually h'⟩

/-- `C¹` regularity of `p ↦ atPoint u p` on `s` gives that of the coefficient map `coefOf u` (helper of
`lem_passing_flat`). -/
theorem lpf_coefOf_contDiffOn {u : TauCeti.RoughForm 𝓘₇ E7 ℝ 3} {s : Set E7}
    (h : ContDiffOn ℝ 1 (fun p => atPoint u p) s) : ContDiffOn ℝ 1 (coefOf u) s := by
  let ℓ : Alt 3 →ₗ[ℝ] EuclideanSpace ℝ (Fin 35) :=
    { toFun := fun w => WithLp.toLp 2 (fun n => w (fun r => E7.e (incTriple n r)))
      map_add' := fun a b => by ext n; simp
      map_smul' := fun c a => by ext n; simp }
  have : coefOf u = (LinearMap.toContinuousLinearMap ℓ) ∘ (fun p => atPoint u p) := by
    funext y; rfl
  rw [this]
  exact (LinearMap.toContinuousLinearMap ℓ).contDiff.comp_contDiffOn h

/-- **Passing to the limit, flat case, uniform-approximation form (proved from `BlowupFlat.lean`/`BlowupDeleted.lean`).** Given a flat
blow-up sequence `S` (models with explicit charts, sizes `→ ∞`, errors `→ 0`, uniform bounds, all
capped or all uncapped; from `select_models`) and the forms `F` of the contradiction argument, there
are a subsequence `φs`, a family `𝓕` of affine subspaces of `ℝ⁷` (`DeletedFamily 𝓕 S.N`, `L = deletedSet 𝓕`,
`0 ∉ L`), a 3-form `u` on `ℝ⁷` and `C` with: `u` is `C¹` off `L`; `𝒟_{𝖳,0}u = 0` off `L` (for the
constant `φ₀`); `|u| ≤ C dist(·,L)^δ`; `u(0) ≠ 0`; uncapped: `dist(·, L)` unbounded; capped: for every
`A ∈ Fg` an affine map `p ↦ Ap + b` preserving `ℝ⁷ ∖ L` and leaving `u` invariant, and, if `u ≡ c` off
`L`, `w_δ(x_n)⁻¹ (Π_K η_n)_a → ⟨c, kb_a⟩_{φ₀}`.
Proof: `flat_base_dist` and `deleted_set_subseq` for `𝓕`; `allowed_reps_subseq`;
`flat_readings_limit` (bounds through (A8), Arzelà–Ascoli, gluing by (A4)); `flat_limit_equation`;
`flat_limit_props`; `flat_limit_invariant`; `flat_kernel_projection` (all in `BlowupFlat.lean`);
`unbounded_of_rate`. -/
theorem lem_passing_flat (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : FlatSeq H i x) (F : ContraForms H i x) :
    ∃ (φs : ℕ → ℕ) (𝓕 : Set (AffineSubspace ℝ E7)) (u : TauCeti.RoughForm 𝓘₇ E7 ℝ 3) (C : ℝ),
      StrictMono φs ∧ DeletedFamily 𝓕 S.N ∧ (0 : E7) ∉ deletedSet 𝓕 ∧
      ContDiffOn ℝ 1 (coefOf u) (deletedSet 𝓕)ᶜ ∧
      (∀ y ∈ (deletedSet 𝓕)ᶜ, atPoint (k := 4) (TauCeti.mextDeriv u) y = 0 ∧
        atPoint (k := 5) (TauCeti.mextDeriv
          (fun z => starφ stdPhi three_add_four (opSφ stdPhi (u z)))) y = 0 ∧
        ∀ Z, gaugeFun (fun _ => stdPhi) (fun z => opTφ stdPhi (u z)) y Z = 0) ∧
      (∀ p ∈ (deletedSet 𝓕)ᶜ, ‖coefOf u p‖ ≤ C * infDist p (deletedSet 𝓕) ^ δ) ∧ coefOf u 0 ≠ 0 ∧
      ((∀ n, (S.m n).cap = none) → ¬ BddAbove (range fun p : E7 => infDist p (deletedSet 𝓕))) ∧
      ((∀ n, (S.m n).cap.isSome) →
        (∀ A ∈ H.models.grp.Fg, ∃ b : E7, ∀ p ∈ (deletedSet 𝓕)ᶜ, A p + b ∉ deletedSet 𝓕 ∧
          pullAlt (A.toContinuousLinearEquiv : E7 →L[ℝ] E7) (atPoint u (A p + b)) = atPoint u p) ∧
        ∀ c : Alt 3, (∀ p ∈ (deletedSet 𝓕)ᶜ, atPoint u p = c) → ∀ a : Fin 7,
          Tendsto (fun n => ((D (i (φs n))).w δ (x (φs n)))⁻¹ *
            ((D (i (φs n))).PiK (H.κ (i (φs n))) (F.η (φs n))) a) atTop
            (𝓝 (inner3φ stdPhi c (H.kb a)))) := by
  classical
  -- step 1: base point, shift
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 (flat_base_dist H S)
  have hψ0 : StrictMono (fun n : ℕ => n + n₀) := fun a b h => Nat.add_lt_add_right h n₀
  -- step 2: deleted sets
  obtain ⟨φ1, 𝓕, hφ1, hloc, hne, hconv1⟩ := deleted_set_subseq' S.N (max S.Dm 2)
    (fun n => (S.m (n + n₀)).comps)
    (fun n P hP => (S.m (n + n₀)).codim P hP)
    (fun n x' => ⟨((S.m (n + n₀)).locFin x').1,
      ((S.m (n + n₀)).locFin x').2.trans (S.good (n + n₀)).1⟩)
    (fun n => (hn₀ (n + n₀) (Nat.le_add_left _ _)).1)
    (fun n => (hn₀ (n + n₀) (Nat.le_add_left _ _)).2)
  have hψ : StrictMono ((fun n : ℕ => n + n₀) ∘ φ1) := hψ0.comp hφ1
  set S2 := (S.comp _ hψ0).comp φ1 hφ1 with hS2
  set F2 := (F.comp _ hψ0).comp φ1 hφ1 with hF2
  have hi2 : Tendsto ((i ∘ fun n : ℕ => n + n₀) ∘ φ1) atTop atTop :=
    (hi.comp hψ0.tendsto_atTop).comp hφ1.tendsto_atTop
  have hdist2 : TendstoLocallyUniformly (fun n (p : E7) => infDist p (S2.m n).L)
      (fun p => infDist p (deletedSet 𝓕)) atTop := hconv1
  obtain ⟨φs, u, hφs, hC1, hconv⟩ := flat_readings_limit' H hi2 S2 F2 𝓕 hloc hdist2
  have hL : IsClosed (deletedSet 𝓕) := hloc.isClosed
  have hdist3 := lpf_tlu_comp hdist2 φs hφs.tendsto_atTop
  obtain ⟨h0L, hu0, C, hCb⟩ := flat_limit_props H hi2 S2 F2 hφs hL hconv hdist3
  have heq := flat_limit_equation' H hi2 S2 F2 hφs hL hC1 hconv hdist3
  have hC1' := lpf_coefOf_contDiffOn hC1
  have hunc : (∀ n, (S.m n).cap = none) →
      ¬ BddAbove (range fun p : E7 => infDist p (deletedSet 𝓕)) := by
    intro hnone
    refine unbounded_of_rate hdist2 S.Cu (fun n T hT => ?_)
    exact (S.good (φ1 n + n₀)).2.2 (hnone _) T hT
  rcases S.capType with hcap | hnone
  · have hcapS2 : ∀ n, (S2.m n).cap.isSome := fun n => hcap _
    have hrep : ∀ (n : ℕ) (A : H.models.grp.Fg), ∃ g : AllowedMap,
        g ∈ (S2.m (φs n)).allowed ∧ g.A = A ∧ ‖g.b‖ ≤ S.Dm := by
      intro n A
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (hcap (φ1 (φs n) + n₀))
      obtain ⟨g, hg, hgA, hgb⟩ := ((S.good _).2.1 d hd).2.2 A A.2
      exact ⟨g, hg, hgA, hgb⟩
    choose g hg hgA hgb using hrep
    obtain ⟨ψ2, bl, hψ2, hbl⟩ := allowed_reps_subseq S.Dm (fun n A => (g n A).b) hgb
    refine ⟨(fun n => n + n₀) ∘ φ1 ∘ φs ∘ ψ2, 𝓕, u, C, ?_, hloc, h0L, hC1', heq, hCb, hu0, hunc, ?_⟩
    · exact hψ.comp (hφs.comp hψ2)
    · intro _
      have hconv' := hconv.comp hψ2
      have hdist' := lpf_tlu_comp hdist3 ψ2 hψ2.tendsto_atTop
      refine ⟨fun A hA => ⟨bl ⟨A, hA⟩, ?_⟩, ?_⟩
      · exact flat_limit_invariant' H hi2 S2 F2 (hφs.comp hψ2) hL hne hconv' hC1.continuousOn hdist' A
          (fun n => g (ψ2 n) ⟨A, hA⟩) (fun n => hg (ψ2 n) _) (fun n => hgA _ _) (bl ⟨A, hA⟩) (hbl _)
      · intro c hc a
        exact flat_kernel_projection' H hi2 S2 F2 (hφs.comp hψ2) hL hconv' hdist' hcapS2 c hc a
  · refine ⟨(fun n => n + n₀) ∘ φ1 ∘ φs, 𝓕, u, C, hψ.comp hφs, hloc, h0L, hC1', heq, hCb, hu0,
      hunc, ?_⟩
    intro hc
    exact absurd (hc 0) (by simp [hnone 0])

/-- **Passing to the limit, core case (proved from `BlowupCore.lean`).** For a core blow-up sequence `S`
(good core models with `κ ≥ t > 0`, common atlas `chartY`, explicit charts, (A8)) and the forms `F`:
there is a smooth 3-form `ζ` on `ℝ³ × Y` with `𝒟_{𝖳,0}ζ = 0` for `φ_N = phiN`, `|ζ|_{g_{φ_N}} ≤ C(1 + r)^δ`
and `ζ ≠ 0`. Proof: `core_readings_limit` (bounds through (A8), Arzelà–Ascoli on the
fixed atlas of `Y`; base points `y₀ n` stay in `{r ≤ 2/t}`, compact), `core_limit_equation` (for
`phiNκ κl`, `κ n → κl ∈ [t,1]`), decay and non-vanishing as in the flat case, `core_kernel_smooth'`,
`core_kernel_rescale'` (`BlowupCorePassing.lean`; `core_passing`). -/
theorem lem_passing_core (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : CoreSeq H i x) (F : ContraForms H i x) :
    ∃ (ζ : TauCeti.RoughForm 𝓘₇ (E3 × H.Yc.ah.Y) ℝ 3) (C : ℝ),
      TauCeti.IsSmoothForm 𝓘₇ ∞ ζ ∧ IsKernelDT0 (phiN H.Yc) ζ ∧
      (∀ p, formNorm (phiN H.Yc p) (ζ p) ≤ C * (1 + H.Yc.ah.r p.2) ^ δ) ∧ ∃ p, ζ p ≠ 0 :=
  core_passing H hi S F

/-- **The flat case of the uniform estimate for three-forms is contradictory (proved from `lem_passing_flat` and the lemmas
`flat_bridge`, `DeletedFamily.isClosed`, `alt3_eq_of_coef`, `inner3φ_definite_span`).**
Uncapped: `flat_liouville` (`n = 7`) and the unbounded distance give `coefOf u = 0` off `L`, against
`coefOf u 0 ≠ 0`. Capped: `u ≡ c`, `c` fixed by `Fg`, so `c ∈ span kb`; `⟨c, kb_a⟩_{φ₀} = 0` because
`w⁻¹(Π_Kη)_a → 0`; hence `c = 0`. -/
theorem flat_case_absurd (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : FlatSeq H i x) (F : ContraForms H i x) : False := by
  obtain ⟨φs, 𝓕, u, C, hφs, hloc, h0, hC1, heq, hbd, hne, hunb, hcapd⟩ := lem_passing_flat H hi S F
  have hLc : IsClosed (deletedSet 𝓕) := hloc.isClosed
  have htab := (flat_bridge (deletedSet 𝓕)ᶜ hLc.isOpen_compl u hC1).1 heq
  obtain ⟨⟨c', hc'⟩, hzero⟩ := DiracTable.flat_liouville dTTable (fun l => Pi.single l 1)
    (fun l l' => DiracTable.single_dot l l') 𝓕 hloc.1 S.N hloc.2 H.hδ H.hδ0 (coefOf u) hC1
    htab hbd
  rcases S.capType with hcap | hcap
  · -- capped: the limit is a constant `c` fixed by `Fg`
    obtain ⟨hinv, hproj⟩ := hcapd hcap
    have hconst : ∀ p ∈ (deletedSet 𝓕)ᶜ, atPoint u p = atPoint u 0 := by
      intro p hp
      apply alt3_eq_of_coef
      intro n
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 35) => v n) ((hc' p hp).trans (hc' 0 h0).symm)
      simp only [coefOf] at h1
      exact h1
    obtain ⟨c, hc⟩ : ∃ c : Alt 3, ∀ p ∈ (deletedSet 𝓕)ᶜ, atPoint u p = c := ⟨_, hconst⟩
    have hfix : ∀ A ∈ H.models.grp.Fg,
        pullAlt (A.toContinuousLinearEquiv : E7 →L[ℝ] E7) c = c := by
      intro A hA
      obtain ⟨b, hb⟩ := hinv A hA
      obtain ⟨hb1, hb2⟩ := hb 0 h0
      rw [hc _ hb1, hc _ h0] at hb2
      exact hb2
    obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
      (H.models.grp.kb_span c hfix)
    have horth : ∀ a, inner3φ stdPhi c (H.kb a) = 0 := by
      intro a
      refine tendsto_nhds_unique (hproj c hc a) ?_
      refine squeeze_zero_norm (fun n => ?_) (F.hPi.comp hφs.tendsto_atTop)
      have hLb : 0 < (D (i (φs n))).Lb :=
        (D (i (φs n))).gs_pos.trans ((D (i (φs n))).gs_lt.trans (D (i (φs n))).LT_lt)
      have hw0 : 0 ≤ ((D (i (φs n))).w δ (x (φs n)))⁻¹ :=
        inv_nonneg.2 (Real.rpow_nonneg (div_nonneg ((D (i (φs n))).ρ_pos _).le hLb.le) _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0]
      calc ((D (i (φs n))).w δ (x (φs n)))⁻¹ *
            |((D (i (φs n))).PiK (H.κ (i (φs n))) (F.η (φs n))) a|
          ≤ 1 * ‖(D (i (φs n))).PiK (H.κ (i (φs n))) (F.η (φs n))‖ :=
            mul_le_mul (w_inv_le_one _ H.hδ0.le _) (PiLp.norm_apply_le _ a) (abs_nonneg _)
              zero_le_one
        _ = _ := one_mul _
    have hc0 : c = 0 := inner3φ_definite_span stdPhi H.kb β c hβ.symm horth
    have h00 : atPoint u (0 : E7) = 0 := (hc 0 h0).trans hc0
    apply hne
    ext n
    have h2 := congrArg (fun f : Alt 3 => f (fun r => E7.e (incTriple n r))) h00
    simp only [coefOf] at h2 ⊢
    first
      | exact h2
      | convert h2 using 2
  · -- uncapped: `dist(·, L)` unbounded, so `u = 0`
    exact hne (hzero (hunb hcap) 0 h0)

/-- **Chain of the local estimates (helper of `ED_contra_seq`).** There is `K ≥ 1` such that for large `i`
and every `C¹` form `η` with finite norm, `‖η‖_{C^{1,α}_δ} ≤ K (‖Pη‖ + ‖dΘ'η‖ + ‖𝔤*(𝖳η)‖ + ‖η‖_{C^0_δ})`
(`lem_localscaled` on half balls followed by `half_full_comparison`, with `|τ₀| L_b < 1` eventually). -/
theorem ued_chain (H : L2Hyps D α δ) : ∃ K : ℝ≥0, 1 ≤ K ∧ ∀ᶠ i in atTop,
    ∀ η : TauCeti.RoughForm 𝓘₇ (D i).M ℝ 3, TauCeti.IsSmoothForm 𝓘₇ 1 η →
      (H.G.atlas i).weightedNorm 1 δ 0 η ≠ ⊤ →
      (H.G.atlas i).weightedNorm 1 δ 0 η ≤ K * ((H.G.atlas i).weightedNorm 0 δ 1 ((D i).P η) +
        (H.G.atlas i).weightedNorm 0 δ 1 ((D i).dThetaPrime η) +
        (H.G.atlas i).weightedNorm 0 δ 1 ((D i).gaugeT η) +
        ScaleAtlas.weightedSupNorm (D i) δ η) := by
  obtain ⟨C₁, hC₁⟩ := lem_localscaled H.hα H.hα1 H.G.c₀_pos H.G.c₀_lt_one (C₀ := H.G.C₀)
  obtain ⟨C₂, hC₂⟩ := half_full_comparison H 1 0 le_rfl
  refine ⟨C₂ * C₁ + 1, le_add_self, ?_⟩
  filter_upwards [H.scales.τ₀_Lb.eventually (gt_mem_nhds one_pos)] with i hi η hη hfin
  have h1 := hC₁ (D i) (H.G.atlas i) hi.le δ ⟨H.hδ.le, H.hδ0.le⟩ η hη hfin
  have h2 := hC₂ i η hη
  simp only [Nat.cast_zero] at h2
  refine h2.trans ?_
  calc (C₂ : ℝ≥0∞) * (H.G.atlas i).weightedNormOn (H.G.c₀ / 2) 1 δ 0 η
      ≤ (C₂ : ℝ≥0∞) * ((C₁ : ℝ≥0∞) * _) := by gcongr
    _ = ((C₂ * C₁ : ℝ≥0) : ℝ≥0∞) * _ := by rw [ENNReal.coe_mul, mul_assoc]
    _ ≤ _ := by gcongr; exact_mod_cast le_self_add

/-- **The contradiction sequence of the uniform estimate for three-forms.** If `thm_ED` fails, there are indices
`i n → ∞`, points `x n` and forms `ContraForms H i x`.
Proof plan. Negation: for every `C : ℝ≥0` (take `C = n + 1`), frequently in `i` there is a `C¹` `η` with
finite norm `N(η)` and `N(η) > C · RHS(η)`; extract `i n` strictly increasing
(`Filter.extraction_of_frequently_atTop`-type, choosing `η n`). `N(η) > 0`; normalise by `N(η)`:
`weightedNorm` and `weightedSupNorm` are absolutely homogeneous (from `holderENormOn` of `c • f`), `P`,
`dThetaPrime`, `gaugeT`, `PiK` are linear (`mextDeriv` linear, `fderiv Θ` linear), so `N = 1` and
`RHS < 1/(n+1)`, in particular the three norms and `‖Π_Kη‖` tend to `0`. Local estimate: eventually
`|τ₀| L_b ≤ 1` (`H.scales.τ₀_Lb`); `lem_localscaled` (constants `c₀, C₀` of `H.G`, `δ ∈ [-1,0]`) and
`half_full_comparison` (`j = 1`, `m = 0`) give `1 ≤ C₁C₂(RHS + ‖η‖_{C^0_δ})`, so eventually
`weightedSupNorm ≥ 1/(2C₁C₂)` and a point `x n` with `w(x n)⁻¹|η n (x n)| ≥ c := 1/(4C₁C₂)`
(definition of `weightedSupNorm` as a supremum, `ENNReal.lt_iSup_iff`); drop finitely many terms. -/
theorem ED_contra_seq (H : L2Hyps D α δ)
    (hfail : ¬ ∃ C : ℝ≥0, ∀ᶠ i in atTop, ∀ η : TauCeti.RoughForm 𝓘₇ (D i).M ℝ 3,
      TauCeti.IsSmoothForm 𝓘₇ 1 η → (H.G.atlas i).weightedNorm 1 δ 0 η ≠ ⊤ →
      (H.G.atlas i).weightedNorm 1 δ 0 η ≤ C * ((H.G.atlas i).weightedNorm 0 δ 1 ((D i).P η) +
        (H.G.atlas i).weightedNorm 0 δ 1 ((D i).dThetaPrime η) +
        (H.G.atlas i).weightedNorm 0 δ 1 ((D i).gaugeT η) +
        ENNReal.ofReal ‖(D i).PiK (H.κ i) η‖)) :
    ∃ (i : ℕ → ℕ) (x : ∀ n, (D (i n)).M), Tendsto i atTop atTop ∧ Nonempty (ContraForms H i x) := by
  obtain ⟨K, hK1, hKev⟩ := ued_chain H
  have hfreq : ∀ C : ℝ≥0, ∃ᶠ i in atTop, ∃ η : TauCeti.RoughForm 𝓘₇ (D i).M ℝ 3,
      TauCeti.IsSmoothForm 𝓘₇ 1 η ∧ (H.G.atlas i).weightedNorm 1 δ 0 η ≠ ⊤ ∧
      (C : ℝ≥0∞) * ((H.G.atlas i).weightedNorm 0 δ 1 ((D i).P η) +
        (H.G.atlas i).weightedNorm 0 δ 1 ((D i).dThetaPrime η) +
        (H.G.atlas i).weightedNorm 0 δ 1 ((D i).gaugeT η) +
        ENNReal.ofReal ‖(D i).PiK (H.κ i) η‖) < (H.G.atlas i).weightedNorm 1 δ 0 η := by
    intro C hC
    apply hfail
    refine ⟨C, ?_⟩
    filter_upwards [hC] with i hi η h1 h2
    by_contra h3
    exact hi ⟨η, h1, h2, not_le.1 h3⟩
  set Cn : ℕ → ℝ≥0 := fun n => ((n : ℝ≥0) + 1) * (2 * K) with hCn
  obtain ⟨φ, hφ, hφP⟩ := Filter.extraction_forall_of_frequently
    (P := fun n i => (∃ η : TauCeti.RoughForm 𝓘₇ (D i).M ℝ 3,
      TauCeti.IsSmoothForm 𝓘₇ 1 η ∧ (H.G.atlas i).weightedNorm 1 δ 0 η ≠ ⊤ ∧
      (Cn n : ℝ≥0∞) * ((H.G.atlas i).weightedNorm 0 δ 1 ((D i).P η) +
        (H.G.atlas i).weightedNorm 0 δ 1 ((D i).dThetaPrime η) +
        (H.G.atlas i).weightedNorm 0 δ 1 ((D i).gaugeT η) +
        ENNReal.ofReal ‖(D i).PiK (H.κ i) η‖) < (H.G.atlas i).weightedNorm 1 δ 0 η) ∧
      ∀ η : TauCeti.RoughForm 𝓘₇ (D i).M ℝ 3, TauCeti.IsSmoothForm 𝓘₇ 1 η →
      (H.G.atlas i).weightedNorm 1 δ 0 η ≠ ⊤ →
      (H.G.atlas i).weightedNorm 1 δ 0 η ≤ K * ((H.G.atlas i).weightedNorm 0 δ 1 ((D i).P η) +
        (H.G.atlas i).weightedNorm 0 δ 1 ((D i).dThetaPrime η) +
        (H.G.atlas i).weightedNorm 0 δ 1 ((D i).gaugeT η) +
        ScaleAtlas.weightedSupNorm (D i) δ η))
    (fun n => (hfreq (Cn n)).and_eventually hKev)
  choose η0 h0s h0f h0lt using fun n => (hφP n).1
  have hchain := fun n => (hφP n).2
  have hN0pos : ∀ n, (H.G.atlas (φ n)).weightedNorm 1 δ 0 (η0 n) ≠ 0 := fun n h => by
    have := h0lt n; rw [h] at this; exact not_lt_zero this
  set N0 : ℕ → ℝ := fun n => ((H.G.atlas (φ n)).weightedNorm 1 δ 0 (η0 n)).toReal with hN0def
  have hN0 : ∀ n, 0 < N0 n := fun n => ENNReal.toReal_pos (hN0pos n) (h0f n)
  have hcpos : ∀ n, 0 < (N0 n)⁻¹ := fun n => inv_pos.2 (hN0 n)
  have hsm : ∀ n, TauCeti.IsSmoothForm 𝓘₇ 1 ((N0 n)⁻¹ • η0 n) := fun n => (h0s n).smul _
  have hdata := fun n => ued_scale_data H (φ n) (η0 n) (h0s n) (N0 n)⁻¹ (hcpos n)
  have hcN : ∀ n, ENNReal.ofReal (N0 n)⁻¹ * (H.G.atlas (φ n)).weightedNorm 1 δ 0 (η0 n) = 1 := by
    intro n
    conv_lhs => rw [← ENNReal.ofReal_toReal (h0f n)]
    rw [← ENNReal.ofReal_mul (hcpos n).le]
    rw [show (N0 n)⁻¹ * ((H.G.atlas (φ n)).weightedNorm 1 δ 0 (η0 n)).toReal = 1 from
      inv_mul_cancel₀ (hN0 n).ne']
    simp
  have hN1 : ∀ n, (H.G.atlas (φ n)).weightedNorm 1 δ 0 ((N0 n)⁻¹ • η0 n) = 1 := fun n => by
    rw [(hdata n).1, hcN n]
  have hR3 : ∀ n, uedR3 H (φ n) ((N0 n)⁻¹ • η0 n) = ENNReal.ofReal (N0 n)⁻¹ * uedR3 H (φ n) (η0 n) := by
    intro n
    unfold uedR3
    rw [(hdata n).2.1, (hdata n).2.2.1, (hdata n).2.2.2.1]
    ring
  have hlt1 : ∀ n, (Cn n : ℝ≥0∞) * (uedR3 H (φ n) ((N0 n)⁻¹ • η0 n) +
      ENNReal.ofReal ‖(D (φ n)).PiK (H.κ (φ n)) ((N0 n)⁻¹ • η0 n)‖) < 1 := by
    intro n
    rw [hR3 n, (hdata n).2.2.2.2]
    have h1 := h0lt n
    change (Cn n : ℝ≥0∞) * (uedR3 H (φ n) (η0 n) + _) < _ at h1
    calc (Cn n : ℝ≥0∞) * (ENNReal.ofReal (N0 n)⁻¹ * uedR3 H (φ n) (η0 n) +
          ENNReal.ofReal (N0 n)⁻¹ * ENNReal.ofReal ‖(D (φ n)).PiK (H.κ (φ n)) (η0 n)‖)
        = ((Cn n : ℝ≥0∞) * (uedR3 H (φ n) (η0 n) +
            ENNReal.ofReal ‖(D (φ n)).PiK (H.κ (φ n)) (η0 n)‖)) * ENNReal.ofReal (N0 n)⁻¹ := by ring
      _ < (H.G.atlas (φ n)).weightedNorm 1 δ 0 (η0 n) * ENNReal.ofReal (N0 n)⁻¹ :=
        ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.2 (hcpos n)).ne' ENNReal.ofReal_ne_top h1
      _ = 1 := by rw [mul_comm]; exact hcN n

  obtain ⟨η, hη⟩ : ∃ η : ∀ n, TauCeti.RoughForm 𝓘₇ (D (φ n)).M ℝ 3,
      ∀ n, η n = (N0 n)⁻¹ • η0 n := ⟨fun n => (N0 n)⁻¹ • η0 n, fun _ => rfl⟩
  have hsm' : ∀ n, TauCeti.IsSmoothForm 𝓘₇ 1 (η n) := fun n => by rw [hη]; exact hsm n
  have hN1' : ∀ n, (H.G.atlas (φ n)).weightedNorm 1 δ 0 (η n) = 1 := fun n => by
    rw [hη]; exact hN1 n
  have hlt1' : ∀ n, (Cn n : ℝ≥0∞) * (uedR3 H (φ n) (η n) +
      ENNReal.ofReal ‖(D (φ n)).PiK (H.κ (φ n)) (η n)‖) < 1 := fun n => by
    rw [hη]; exact hlt1 n
  have h2K1 : (1 : ℝ≥0) ≤ 2 * K := le_trans hK1 (le_mul_of_one_le_left zero_le one_le_two)
  have hCn2K : ∀ n : ℕ, ((2 * K : ℝ≥0) : ℝ≥0∞) ≤ (Cn n : ℝ≥0∞) := fun n => by
    have : 2 * K ≤ Cn n := by
      simp only [hCn]
      exact le_mul_of_one_le_left zero_le (by simp)
    exact_mod_cast this
  have hCnn : ∀ n : ℕ, ((n : ℝ≥0∞) + 1) ≤ (Cn n : ℝ≥0∞) := fun n => by
    have : (n : ℝ≥0) + 1 ≤ Cn n := by
      simp only [hCn]
      exact le_mul_of_one_le_right zero_le h2K1
    exact_mod_cast this
  have h_R3_lt : ∀ n, ((2 * K : ℝ≥0) : ℝ≥0∞) * uedR3 H (φ n) (η n) < 1 := fun n =>
    lt_of_le_of_lt (mul_le_mul' (hCn2K n) le_self_add) (hlt1' n)
  have h_R3_le : ∀ n, uedR3 H (φ n) (η n) ≤ ((n : ℝ≥0∞) + 1)⁻¹ := fun n => by
    rw [ENNReal.le_inv_iff_mul_le]
    calc uedR3 H (φ n) (η n) * ((n : ℝ≥0∞) + 1)
        ≤ (uedR3 H (φ n) (η n) + ENNReal.ofReal ‖(D (φ n)).PiK (H.κ (φ n)) (η n)‖) * (Cn n : ℝ≥0∞) :=
          mul_le_mul' le_self_add (hCnn n)
      _ = (Cn n : ℝ≥0∞) * (uedR3 H (φ n) (η n) +
          ENNReal.ofReal ‖(D (φ n)).PiK (H.κ (φ n)) (η n)‖) := mul_comm _ _
      _ ≤ 1 := (hlt1' n).le
  have h_P_le : ∀ n, ENNReal.ofReal ‖(D (φ n)).PiK (H.κ (φ n)) (η n)‖ ≤ ((n : ℝ≥0∞) + 1)⁻¹ := fun n => by
    rw [ENNReal.le_inv_iff_mul_le]
    calc ENNReal.ofReal ‖(D (φ n)).PiK (H.κ (φ n)) (η n)‖ * ((n : ℝ≥0∞) + 1)
        ≤ (uedR3 H (φ n) (η n) + ENNReal.ofReal ‖(D (φ n)).PiK (H.κ (φ n)) (η n)‖) * (Cn n : ℝ≥0∞) :=
          mul_le_mul' le_add_self (hCnn n)
      _ = (Cn n : ℝ≥0∞) * (uedR3 H (φ n) (η n) +
          ENNReal.ofReal ‖(D (φ n)).PiK (H.κ (φ n)) (η n)‖) := mul_comm _ _
      _ ≤ 1 := (hlt1' n).le
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using this
  have hD' : Tendsto (fun n => uedR3 H (φ n) (η n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv (fun n => zero_le) h_R3_le
  have hPi' : Tendsto (fun n => ‖(D (φ n)).PiK (H.κ (φ n)) (η n)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    have := ENNReal.toReal_mono (by simp) (h_P_le n)
    rw [ENNReal.toReal_ofReal (norm_nonneg _)] at this
    have h5 : ((n : ℝ≥0∞) + 1).toReal = (n : ℝ) + 1 := by
      rw [ENNReal.toReal_add (by simp) (by simp)]; simp
    rw [ENNReal.toReal_inv, h5] at this
    simpa [one_div] using this
  have hKpos : (0 : ℝ) < K := lt_of_lt_of_le one_pos (by exact_mod_cast hK1)
  have hx : ∀ n, ∃ x : (D (φ n)).M,
      ((K : ℝ) * 4)⁻¹ < ((D (φ n)).w δ x)⁻¹ * formNorm ((D (φ n)).φ x) (η n x) := by
    intro n
    by_contra hcon
    push Not at hcon
    have hS : ScaleAtlas.weightedSupNorm (D (φ n)) δ (η n) ≤ ENNReal.ofReal (((K : ℝ) * 4)⁻¹) :=
      iSup_le fun x => ENNReal.ofReal_le_ofReal (hcon x)
    have h1 := hchain n (η n) (hsm' n) (by rw [hN1' n]; exact ENNReal.one_ne_top)
    rw [hN1' n] at h1
    have hRfin : uedR3 H (φ n) (η n) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp) (h_R3_le n)
    have hSfin : ScaleAtlas.weightedSupNorm (D (φ n)) δ (η n) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hS
    have hb : (K : ℝ≥0∞) * (uedR3 H (φ n) (η n) + ScaleAtlas.weightedSupNorm (D (φ n)) δ (η n)) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.2 ⟨hRfin, hSfin⟩)
    have h1' := ENNReal.toReal_mono hb h1
    have h2' := ENNReal.toReal_mono ENNReal.one_ne_top (h_R3_lt n).le
    have h3' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hS
    rw [ENNReal.toReal_ofReal (by positivity)] at h3'
    simp only [ENNReal.toReal_mul, ENNReal.toReal_add hRfin hSfin, ENNReal.toReal_one,
      ENNReal.coe_toReal, NNReal.coe_mul, NNReal.coe_ofNat] at h1' h2'
    set r := (uedR3 H (φ n) (η n)).toReal
    set s := (ScaleAtlas.weightedSupNorm (D (φ n)) δ (η n)).toReal
    have hKs : (K : ℝ) * s ≤ 1 / 4 := by
      calc (K : ℝ) * s ≤ K * (((K : ℝ) * 4)⁻¹) := mul_le_mul_of_nonneg_left h3' hKpos.le
        _ = 1 / 4 := by field_simp
    nlinarith
  choose x hx using hx
  exact ⟨φ, x, hφ.tendsto_atTop, ⟨ContraForms.mk η hsm' (fun n => (hN1' n).le) hD' hPi'
    (((K : ℝ) * 4)⁻¹) (by positivity) (fun n => (hx n).le)⟩⟩

/-- **Every contradiction sequence is contradictory.** `select_models`, then
`flat_case_absurd` or `lem_passing_core` with `prop_core`. -/
theorem blowup_absurd (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (F : ContraForms H i x) : False := by
  obtain ⟨φ, hφ, hsel⟩ := select_models H i hi x
  have hiφ : Tendsto (i ∘ φ) atTop atTop := hi.comp hφ.tendsto_atTop
  rcases hsel with hS | hS
  · obtain ⟨S⟩ := hS
    exact flat_case_absurd H hiφ S (F.comp φ hφ)
  · obtain ⟨S⟩ := hS
    obtain ⟨ζ, C, hs, hk, hd, p, hp⟩ := lem_passing_core H hiφ S (F.comp φ hφ)
    exact hp (prop_core H.Yc H.hδ0 ζ hs hk hd p)

/-- **Uniform estimate for three-forms, Route A (from `ED_contra_seq` and `blowup_absurd`).** There is `C` such that for large index and
every `C¹` 3-form `η` with finite `C^{1,α}_δ` norm:
`‖η‖_{C^{1,α}_δ} ≤ C(‖Pη‖_{C^{0,α}_{δ;1}} + ‖dΘ'η‖_{C^{0,α}_{δ;1}} + ‖𝔤*(𝖳η)‖_{C^{0,α}_{δ;1}} + |Π_Kη|)`.
Proof: `lem_localscaled` + `half_full_comparison` reduce to `‖η‖_{C^0_δ}`; by contradiction take
`ηₖ` with `‖ηₖ‖_{C^0_δ} = 1` and the right side `→ 0`, points `xₖ` nearly realising the sup, and
the model of `xₖ` (`H.models.model`); flat models: `lem_passing_flat`, then `flat_bridge` and
`DiracTable.flat_liouville` (with `n = 7` and `𝓕 = ml.comps`; weight: in types (ii)-(iv) `dInf`
is the distance, in type (v) `dist ≤ cap` (A3) so `dInf^δ ≤ C dist^δ`): `u = 0` if `d` is unbounded
(contradiction with `u(0) ≠ 0`), else `u = c` constant, `c` invariant under `Fg`
(`flat_liouville_const_fixed`), so `c ∈ span kb` (`TypeVGroup.kb_span`); the covering of (K) and the
layer cake `lintegral_rpow_le_of_meas_le` with `HKernel`(a) give `Π_Kηₖ → (⟨c, kb_a⟩)_a`, which is
`0`, so `c = 0` (`kb_orth`); core models: `lem_passing_core` and `prop_core`. -/
theorem thm_ED (H : L2Hyps D α δ) :
    ∃ C : ℝ≥0, ∀ᶠ i in atTop, ∀ η : TauCeti.RoughForm 𝓘₇ (D i).M ℝ 3,
      TauCeti.IsSmoothForm 𝓘₇ 1 η → (H.G.atlas i).weightedNorm 1 δ 0 η ≠ ⊤ →
      (H.G.atlas i).weightedNorm 1 δ 0 η ≤ C * ((H.G.atlas i).weightedNorm 0 δ 1 ((D i).P η) +
        (H.G.atlas i).weightedNorm 0 δ 1 ((D i).dThetaPrime η) +
        (H.G.atlas i).weightedNorm 0 δ 1 ((D i).gaugeT η) +
        ENNReal.ofReal ‖(D i).PiK (H.κ i) η‖) := by
  by_contra hfail
  obtain ⟨i, x, hi, ⟨F⟩⟩ := ED_contra_seq H hfail
  exact blowup_absurd H hi F

/-- **Uniform estimate for the gauge pairs `(V,u)` (by reference to `thm_Eg''`, `BlowupPairPassing.lean`).**
There is `C` such that for large index and every `C¹` pair `(V, u)` with finite `C^{1,α}_δ` norms:
`‖(V,u)‖_{C^{1,α}_δ} ≤ C(‖𝔻(V,u)‖_{C^{0,α}_{δ;1}} + ‖d*V♭‖_{C^{0,α}_{δ;1}} + |∫u dμ|)`.
Decomposition: pair chart layer
`PairChart*.lean`, `PairContra.lean`, `BlowupPairFlat.lean`, `BlowupPairCore.lean`. -/
theorem thm_Eg (H : L2Hyps D α δ) :
    ∃ C : ℝ≥0, ∀ᶠ i in atTop, ∀ (V : (x : (D i).M) → TangentSpace 𝓘₇ x) (u : (D i).M → ℝ),
      TauCeti.IsSmoothForm 𝓘₇ 1 (flatφ (D i).φ V) →
      ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) 1 u →
      (H.G.atlas i).weightedNorm 1 δ 0 (flatφ (D i).φ V) ≠ ⊤ →
      (H.G.atlas i).weightedNorm 1 δ 0 (TauCeti.RoughForm.ofFunction 𝓘₇ u) ≠ ⊤ →
      (H.G.atlas i).weightedNorm 1 δ 0 (flatφ (D i).φ V) +
          (H.G.atlas i).weightedNorm 1 δ 0 (TauCeti.RoughForm.ofFunction 𝓘₇ u) ≤
        C * ((H.G.atlas i).weightedNorm 0 δ 1 (diracForm (D i).φ V u) +
          (H.G.atlas i).weightedNorm 0 δ 1
            (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 (D i).φ (flatφ (D i).φ V))) +
          ENNReal.ofReal |(D i).intU u|) := by
  exact thm_Eg'' H

end Existence
end EinsteinSmallDiameter
