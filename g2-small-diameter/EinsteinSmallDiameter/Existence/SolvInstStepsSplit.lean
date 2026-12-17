import EinsteinSmallDiameter.Existence.SolvInstStepsSplit3
import EinsteinSmallDiameter.Existence.SolvInstStepsSplitAux2
import EinsteinSmallDiameter.Existence.SolvInstStepsSplitAux5
import EinsteinSmallDiameter.Existence.SolvInstStepsSplitAux9
import EinsteinSmallDiameter.Existence.SolvInstPiTAux5

/-!
# Linear split, top: transfer to the Route A slice, regularity of solutions, and the step
statements consumed by `SolvInstMain.exists_solvInstData`

Proved here from lemmas: `exists_beta_R'` (Steps 1, 2 and the ellipticity lemma for `𝔻^(t)`; also returns the
injectivity of `𝔻⁽¹⁾` on `𝒱`), `exists_transfer'`, `smooth_sol_conc'`.
`exists_step3'` is in `SolvInstStepsSplit3.lean`.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

/-- **Steps 1 and 2 with the ellipticity lemma for `𝔻^(t)` (proved from the lemmas).** As
`exists_beta_R` of `SolvInstSteps.lean`, with `𝖱 = Rop` and one more conclusion: `𝔻⁽¹⁾` is injective
on `𝒱` (needed by `exists_step3'`). -/
theorem exists_beta_R' : ∃ c > 0, ∀ (D : G2Datum) (O : SolvOps D), DiracInj D →
    (∀ x, formNorm (D.φ x) (D.T₁ x) ≤ c * |D.τ₀|) →
    ∃ (β : YH O →L[ℝ] VH O) (R : XH O →L[ℝ] YH O) (G : Type) (_ : NormedAddCommGroup G)
      (_ : NormedSpace ℝ G) (K : ℝ → XH O × VH O →L[ℝ] G) (C : ℝ → ℝ),
      (∀ v, β (muc O v) = v) ∧ (∀ x, β ((Pc O - R) x) = 0) ∧ BetaChar O β ∧ RChar O R ∧
      (∀ t, IsCompactOperator (K t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ z : XH O × VH O,
        ‖z‖ ≤ C t * ‖((Pc O - t • R).coprod (-(muc O))) z‖ + ‖K t z‖) ∧
      ∀ v : VH O, (O.dirac 1 (VH.val O v)).1 = 0 → v = 0 := by
  obtain ⟨c₁, hc₁, hβ⟩ := exists_beta
  obtain ⟨c₂, hc₂, hS1⟩ := step1
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun D O hI hsmall => ?_⟩
  have h1 : SmallT D c₁ := SmallT.mono hsmall (min_le_left _ _)
  have h2 : SmallT D c₂ := SmallT.mono hsmall (min_le_right _ _)
  obtain ⟨β, hbeta, hβμ, hinj⟩ := hβ D O hI h1
  obtain ⟨C, hC⟩ := hS1 D O h2
  refine ⟨β, Rop O, _, inferInstance, inferInstance, fun _ => C • Kop O, fun _ => C, hβμ,
    fun x => ?_, hbeta, rChar_Rop O, fun _ => (isCompact_Kop O).smul C, fun t ht z => hC t ht z,
    hinj⟩
  -- `β((P - 𝖱)x) = 0`: `B((P - 𝖱)x) = 0` and `BetaChar` + injectivity
  apply hinj
  rw [hbeta]
  exact B_P_sub_R O x

variable {D : G2Datum} (O : SolvOps D)

/-! ### Transfer to the Route A slice -/

/-- **Lemma. The slice change `Π_𝖳 : X_𝒮 ≃ X_𝖳`**, `Π_𝖳η = η - 𝔤W^𝖳_η`,
`W^𝖳_η ∈ H²(TM)` the solution of `𝔤*𝖳𝔤W = 𝔤*𝖳η`. Proof plan: Lax–Milgram on a closed
complement of `ker 𝔤` in `H¹(TM)` for the form `⟪𝖳𝔤W, 𝔤W'⟫_{L²_φ}` (`𝖳 = 1 - (7/9)π₁` is pointwise
symmetric positive definite; coercive by `gmap_garding` + Peetre), `H²` regularity as `gg_reg`
(symbol of `𝔤*𝖳𝔤` positive), boundedness by the closed graph theorem; the inverse is
`η ↦ η - 𝔤W_η'` with the `𝒮²`-decomposition of `exists_gdecomp` (both compositions are the identity
because `𝔤W` terms are killed by the respective slice conditions). -/
theorem exists_PiT : ∃ (Φ : XH O ≃L[ℝ] XTH O) (WT : XH O →L[ℝ] HVF D.toSevenManifold 2),
    ∀ x, XTH.val O (Φ x) = XH.val O x - O.gmap2 (WT x) :=
  PiT.exists_PiT_main O

/-- **Lemma. `η ↦ P(𝔤W)` is compact `H²(TM) → 𝒴`** (the gauge lemma, (i): `P(L_Wφ) = L_W T₁`,
first order in `W`, so `H² → H¹` in both components of `𝒴`, and `H¹ ⊂ L²` is compact). Proof plan:
`P_gaugeMap` on smooth `W`, the operators `W ↦ L_W T₁`, `W ↦ L_W dT₁` extended `H² → H¹` with the
`IsWeakOp` toolkit, density, Rellich (`isCompactOperator_inclusion`); assemble with `exists_mkY`. -/
theorem exists_Pg : ∃ Pg : HVF D.toSevenManifold 2 →L[ℝ] YH O, IsCompactOperator Pg ∧
    ∀ W, (YH.val O (Pg W)).fst = O.P (O.gmap2 W) ∧ (YH.val O (Pg W)).snd = O.dP (O.gmap2 W) := by
  exact GrpF.exists_Pg_aux O

/-- **Lemma. Extensionality in `𝒴` and the transfer identity**: if two elements of `𝒴` have
equal components they are equal (`YH.val` is the injective subtype value); with `exists_Pc`,
`exists_PTc`, `exists_muc`, `exists_PiT`, `exists_Pg` this gives
`PTc(Π_𝖳η) - μv = Pc η - μv - Pg(W^𝖳_η)` (linearity of `O.P`, `O.dP`). -/
theorem transfer_identity (Φ : XH O ≃L[ℝ] XTH O) (WT : XH O →L[ℝ] HVF D.toSevenManifold 2)
    (hΦ : ∀ x, XTH.val O (Φ x) = XH.val O x - O.gmap2 (WT x))
    (Pg : HVF D.toSevenManifold 2 →L[ℝ] YH O)
    (hPg : ∀ W, (YH.val O (Pg W)).fst = O.P (O.gmap2 W) ∧ (YH.val O (Pg W)).snd = O.dP (O.gmap2 W))
    (x : XH O) : PTc O (Φ x) = Pc O x - Pg (WT x) := by
  exact GrpF.transfer_identity_aux O Φ WT hΦ Pg hPg x

/-- **Transfer (proved from the lemmas).** The statement `exists_transfer` of `SolvInstSteps.lean`
(`R` plays no role at `t = 0`). -/
theorem exists_transfer' (R : XH O →L[ℝ] YH O) :
    ∃ (Φ : XH O ≃L[ℝ] XTH O) (KT : XH O × VH O →L[ℝ] YH O), IsCompactOperator KT ∧
      ∀ z : XH O × VH O, PTc O (Φ z.1) - muc O z.2 =
        ((Pc O - (0 : ℝ) • R).coprod (-(muc O))) z - KT z := by
  obtain ⟨Φ, WT, hΦ⟩ := exists_PiT O
  obtain ⟨Pg, hPgc, hPg⟩ := exists_Pg O
  refine ⟨Φ, (Pg.comp WT).comp (ContinuousLinearMap.fst ℝ _ _),
    (hPgc.comp_clm WT).comp_clm _, fun z => ?_⟩
  rw [transfer_identity O Φ WT hΦ Pg hPg z.1]
  simp only [zero_smul, sub_zero, ContinuousLinearMap.coprod_apply, neg_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst']
  abel

/-! ### Regularity of solutions on the Route A slice -/

/-- **Lemma. One bootstrap step for `v`** (the equation of `𝒟_t` at `t = 0`): if
`PTc x - μv` is the class of a smooth 4-form and `η ∈ Hᵏ` (`k ≥ 1`), then `v ∈ H^{k+1}`. Proof plan:
the weak equation of `𝒟_t` at `t = 0` (`noether_P`, `noether_mu`, `B_mu_dirac1`, density) writes
`(𝔻, d*)v = (-τ₀⁻¹B(f) - (ι η ∧ T₂ + τ₀⁻¹ι(f + τ₀⋆𝖲η) ∧ T₁)/vol, 0)`, whose right side is `Hᵏ`
(order-0 operators with smooth coefficients preserve `Hᵏ`: `isWeakOp_pt`); `diracReg_zero`
(`d*V♭ = 0` on `𝒱`). No smallness is needed. -/
theorem reg_v_step (x : XTH O) (v : VH O) (f : TauCeti.RoughForm 𝓘₇ D.M ℝ 4)
    (hf : repY O (PTc O x - muc O v) f) (k : ℕ) (hk : 1 ≤ k)
    (hx : RegF (k : ℝ) (XTH.val O x)) :
    RegV ((k : ℝ) + 1) (VH.val O v).1 ∧ RegF ((k : ℝ) + 1) (VH.val O v).2 := by
  exact GrpF.reg_v_step_aux O x v f hf k hx

/-- **Lemma. One bootstrap step for `η`** (`𝒟_𝖳` regularity): with `f` smooth and
`v ∈ H^{k+1}`, `Pη = f + μv ∈ Hᵏ`, `dPη = df ∈ Hᵏ`, `𝔤*𝖳η = 0`, so `η ∈ H^{k+1}` (`dtReg`; `μ` costs one
derivative: `isWeakOp_d` ∘ `isWeakOp_pt`, i.e. the `IsWeakOp` of `solvOps_mu` at order `k + 1`). -/
theorem reg_eta_step (x : XTH O) (v : VH O) (f : TauCeti.RoughForm 𝓘₇ D.M ℝ 4)
    (hf : repY O (PTc O x - muc O v) f) (k : ℕ) (hk : 1 ≤ k)
    (hv : RegV ((k : ℝ) + 1) (VH.val O v).1 ∧ RegF ((k : ℝ) + 1) (VH.val O v).2) :
    RegF ((k : ℝ) + 1) (XTH.val O x) := by
  exact GrpF.reg_eta_step_aux O x v f hf k hv

/-- **Lemma. From regularity of every order to the conclusion of `smooth_sol_conc`.**
`smooth_of_regF`, `smoothV_of_regV` give smooth `η`, `V`, `u` with the given classes; the slice
condition from `O.gaugeT (XTH.val x) = 0` (`XTS`), `gaugeT_sm` and `smH_injective` (so
`gaugeForm1 φ (opTForm φ η) = 0`, i.e. `GaugeCondT`, `basisForm` coefficients); admissibility from
`VS` (`dstar_sm`, `intU_sm`, `smH_injective` on functions). -/
theorem smooth_sol_of_reg (x : XTH O) (v : VH O)
    (hx : ∀ s : ℝ, 1 ≤ s → RegF s (XTH.val O x))
    (hV : ∀ s : ℝ, 1 ≤ s → RegV s (VH.val O v).1) (hu : ∀ s : ℝ, 1 ≤ s → RegF s (VH.val O v).2) :
    ∃ (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (Vf : (x : D.M) → TangentSpace 𝓘₇ x) (u : D.M → ℝ),
      TauCeti.IsSmoothForm 𝓘₇ ∞ η ∧ SmoothVF D.toSevenManifold Vf ∧
      ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u ∧ GaugeCondT D.φ η ∧ AdmPair D Vf u ∧ repX O x η ∧
      repV O v Vf u := by
  exact GrpF.smooth_sol_of_reg_aux O x v hx hV hu

/-- **Lemma. Regularity is monotone and every class is regular at its own order**
(`RegF s u → RegF s' u` for `r ≤ s' ≤ s`: `inclusion_inclusion`; `RegF r u` by `inclusion_self`;
regularity at a real `s` follows from regularity at `⌈s⌉₊`). -/
theorem regF_of_nat {D : SevenManifold} {k : ℕ} {r : ℝ} (u : HF D k r)
    (h : ∀ n : ℕ, 1 ≤ n → RegF (n : ℝ) u) (hr : r ≤ 1) : ∀ s : ℝ, 1 ≤ s → RegF s u := by
  exact GrpF.regF_of_nat_aux u h hr

/-- **Lemma.** The same for vector fields. -/
theorem regV_of_nat {D : SevenManifold} {r : ℝ} (V : HVF D r)
    (h : ∀ n : ℕ, 1 ≤ n → RegV (n : ℝ) V) (hr : r ≤ 1) : ∀ s : ℝ, 1 ≤ s → RegV s V := by
  exact GrpF.regV_of_nat_aux V h hr

/-- **Lemma.** Every class is regular at its own order. -/
theorem regF_self {D : SevenManifold} {k : ℕ} {r : ℝ} (u : HF D k r) : RegF r u :=
  ⟨le_rfl, u, (formSCP D k).inclusion_self u⟩

/-- Every vector field class is regular at its own order. -/
theorem regV_self {D : SevenManifold} {r : ℝ} (V : HVF D r) : RegV r V :=
  ⟨le_rfl, V, (vecSCP D).inclusion_self V⟩

/-- **Regularity of solutions (proved from the lemmas).** The statement
`smooth_sol_conc` of `SolvInstSteps.lean` (true with no smallness hypothesis). -/
theorem smooth_sol_conc' (x : XTH O) (v : VH O) (f : TauCeti.RoughForm 𝓘₇ D.M ℝ 4)
    (hf : repY O (PTc O x - muc O v) f) :
    ∃ (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (Vf : (x : D.M) → TangentSpace 𝓘₇ x) (u : D.M → ℝ),
      TauCeti.IsSmoothForm 𝓘₇ ∞ η ∧ SmoothVF D.toSevenManifold Vf ∧
      ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u ∧ GaugeCondT D.φ η ∧ AdmPair D Vf u ∧ repX O x η ∧
      repV O v Vf u := by
  have hboot := Solv.bootstrap (fun k => RegF (k : ℝ) (XTH.val O x))
    (fun k => RegV (k : ℝ) (VH.val O v).1 ∧ RegF (k : ℝ) (VH.val O v).2)
    (by simpa using regF_self (XTH.val O x))
    (fun k hk => by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · -- `k = 0`: regularity `1` of `v` is its own order
        have e : (((0 : ℕ) + 1 : ℕ) : ℝ) = 1 := by norm_num
        show RegV (((0 + 1 : ℕ)) : ℝ) _ ∧ RegF (((0 + 1 : ℕ)) : ℝ) _
        rw [e]
        exact ⟨regV_self _, regF_self _⟩
      · have := reg_v_step O x v f hf k hpos hk
        exact_mod_cast this)
    (fun k hk => by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simpa using regF_self (XTH.val O x)
      · have hk' : RegV ((k : ℝ) + 1) (VH.val O v).1 ∧ RegF ((k : ℝ) + 1) (VH.val O v).2 := by
          exact_mod_cast hk
        exact_mod_cast reg_eta_step O x v f hf k hpos hk')
  refine smooth_sol_of_reg O x v
    (regF_of_nat _ (fun n hn => (hboot n hn).1) le_rfl)
    (regV_of_nat _ (fun n hn => ?_) le_rfl) (regF_of_nat _ (fun n hn => ?_) le_rfl)
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using regV_self (VH.val O v).1
    · exact_mod_cast (hboot m hm).2.1
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using regF_self (VH.val O v).2
    · exact_mod_cast (hboot m hm).2.2

end Existence
end EinsteinSmallDiameter
