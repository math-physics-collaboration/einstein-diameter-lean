import EinsteinSmallDiameter.Existence.ChartSystemSymbol
import EinsteinSmallDiameter.Existence.DTFactor
import EinsteinSmallDiameter.Existence.ChartSystemFactorAux1
import EinsteinSmallDiameter.Existence.ChartSystemFactorAux2
import EinsteinSmallDiameter.Existence.ChartSystemFactorAux3
import EinsteinSmallDiameter.Existence.SymbolBridge
import EinsteinSmallDiameter.Existence.ChartSystemFactorTab3

/-!
# The exact Dirac factor of `𝒟_𝖳` at every positive form (split of `exists_dirac_factor`)

The factor table `dTFactor` (`K₀`) is
`G₂`-EQUIVARIANT together with its covector index (at the group
level, for elements `exp X`, `X ∈ 𝔤₂`);
the symbol table `dTSymbol` likewise. Hence transporting `K₀` by a frame `F` of `w`
(`w = F^*φ₀`) does not depend on the choice of `F`, and a GLOBAL smooth `K_w` exists without any
partition of unity:
`K_w(η) = F^* ∘ K₀(η ∘ F⁻¹) ∘ (F^*)⁻¹`, `G_w = (⟨eⁱ∘F⁻¹, eʲ∘F⁻¹⟩)ᵢⱼ = g_w⁻¹`.

Lemmas:
* `factor_phi0` — coordinates `cf, cg` in which the symbol of `𝒟_𝖳` at `φ₀` is the table
  `dTSymbol` (this is the shared bridge of `SymbolBridge.lean`) and in which `K₀ = cf⁻¹ ∘ dTFactor ∘ cg` is invariant under the
  stabiliser of `φ₀` (proof: `K₀` is the symbol of the natural operator
  `𝒦_𝖳(F₄,F₅,Z) = d*F₄ - d((½π₇ - π₁₄)∗F₅) + ½𝔤Z` at `φ₀`; the stabiliser is a group of orientation-preserving
  isometries fixing `φ₀`, `ψ₀`, `∗₀`, `π₇`, `π₁₄`: `csym_stab_isom`, `csym_stab_star`);
* `symDT_pullAlt` — naturality of the symbol under `GL(7)`;
* `symK_smooth`, `symG_smooth` — smoothness on positive forms (frame independence + `csym_smooth_of_frame`);
* `symG_bounds` — `G_w` symmetric, uniformly elliptic on admissible sets;
* `symK_factor` — the identity `K_w(eⁱ)A_w(eʲ) + K_w(eʲ)A_w(eⁱ) = 2G_w^{ij}` (transport of
  `dT_dirac_factor` by `symDT_pullAlt` and the bridge).
`exists_dirac_factor'` (the statement of `exists_dirac_factor`) is proved from them.
-/

open scoped NNReal ENNReal Manifold ContDiff
open Set

namespace EinsteinSmallDiameter
namespace Existence

local notation "V35" => EuclideanSpace ℝ (Fin 35)
local notation "W63" => EuclideanSpace ℝ (Fin 63)

/-- The symbol table `Aⱼ = dTSymbol j` as a map `ℝ³⁵ → ℝ⁶³`. -/
noncomputable def aTab (j : Fin 7) : V35 →L[ℝ] W63 :=
  LinearMap.toContinuousLinearMap
    (Matrix.toEuclideanLin (Matrix.of fun (m : Fin 63) (n : Fin 35) => ((dTSymbol j m n : ℚ) : ℝ)))

/-- The factor table `Kⱼ = dTFactor j` as a map `ℝ⁶³ → ℝ³⁵`. -/
noncomputable def kTab (j : Fin 7) : W63 →L[ℝ] V35 :=
  LinearMap.toContinuousLinearMap
    (Matrix.toEuclideanLin (Matrix.of fun (a : Fin 35) (m : Fin 63) => ((dTFactor j a m : ℚ) : ℝ)))

/-- Pull-back of a triple `(F₄, F₅, Z♭)` by a linear map. -/
noncomputable def pullTriple (B : E7 →L[ℝ] E7) (t : Alt 4 × Alt 5 × Alt 1) : Alt 4 × Alt 5 × Alt 1 :=
  (pullAlt B t.1, pullAlt B t.2.1, pullAlt B t.2.2)

/-- `K₀(ξ)` at `φ₀` on forms, for a covector with coefficients `ξ`, in the coordinates `cf, cg`. -/
noncomputable def kAt0 (cf : Alt 3 ≃L[ℝ] V35) (cg : (Alt 4 × Alt 5 × Alt 1) ≃L[ℝ] W63)
    (ξ : Fin 7 → ℝ) (t : Alt 4 × Alt 5 × Alt 1) : Alt 3 :=
  cf.symm (∑ j, ξ j • kTab j (cg t))

/-- Entry `a` of the table `kTab j` applied to `v`: `∑ₘ (2Kⱼ)ₐₘ/2 · vₘ`, with `fcM2` the integer model of `ChartSystemFactorTab1`. -/
theorem fc_kTab_entry (j : Fin 7) (a : Fin 35) (v : EuclideanSpace ℝ (Fin 63)) :
    (kTab j v) a = ∑ m, ((fcM2 j a m : ℝ) / 2) * v m := by
  have hd : ∀ m, ((dTFactor j a m : ℚ) : ℝ) = (fcM2 j a m : ℝ) / 2 := by
    intro m
    have h := fcM2_eq j a m
    have h2 := k_all j a m
    have h3 : dTFac2 j a m = - fcM2 j a m := by rw [h2, h]; ring
    simp only [dTFactor, h3]; push_cast; ring
  show (Matrix.toEuclideanLin (Matrix.of fun (a : Fin 35) (m : Fin 63) => ((dTFactor j a m : ℚ) : ℝ)) v) a = _
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, hd]

/-- **Sub-lemma of `factor_phi0` (table = natural formula).** In the bridge coordinates `sbCf`, `sbCg`
(increasing index tuples, lexicographic) the table `K₀ = kTab` is the symbol of the formula for `𝒦_𝖳`,
`K₀(ξ)(F₄,F₅,Z) = ι_{ξ♯}F₄ + ξ∧((½π₇ - π₁₄)∗₀F₅) - ½ ξ∧ι_{Z♯}φ₀` (`facKnat`, `ChartSystemFactorAux3.lean`).
The Lean proof is the finite coordinate check, same technique
as `SymbolBridge`: real stages in `ChartSystemFactorTab3`, generated per-`(j,a)` checks in `ChartSystemFactorTab1/2`. -/
theorem fac_kTab_natural (ξ : Fin 7 → ℝ) (t : Alt 4 × Alt 5 × Alt 1) :
    kAt0 sbCf sbCg ξ t = facKnat ξ t := by
  apply sbCf.injective
  rw [kAt0, ContinuousLinearEquiv.apply_symm_apply]
  ext a
  have hL : (∑ j, ξ j • kTab j (sbCg t)) a = ∑ j, ξ j * ∑ m, (fcM2 j a m : ℝ) / 2 * sbOut t m := by
    simp [fc_kTab_entry, sbCg_apply]
  rw [hL, sbCf_apply]
  have hx : t.1.curryLeft (facXiVec ξ) (fun i => E7.e (sbIdx3.t a i)) =
      ∑ j, ξ j * t.1.curryLeft (E7.e j) (fun i => E7.e (sbIdx3.t a i)) := by
    simp [facXiVec, map_sum, map_smul]
  unfold facKnat
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [hx, fc_wd_coef, fc_wd_coef]
  simp only [fc_beta_coef, fc_iotaZ_coef, fc_iota_coef, fc_row]
  rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Invariance of the factor table** in the bridge coordinates: from `fac_kTab_natural` and the
abstract invariance `fac_Knat_equiv` of the natural formula. -/
theorem fac_kInv :
    ∀ C : E7 ≃L[ℝ] E7, pullAlt (C : E7 →L[ℝ] E7) stdPhi = stdPhi →
        ∀ (ξ : Fin 7 → ℝ) (t : Alt 4 × Alt 5 × Alt 1),
          pullAlt (C : E7 →L[ℝ] E7) (kAt0 sbCf sbCg ξ t) =
            kAt0 sbCf sbCg (fun l => ∑ j, ξ j * E7.coord j (C (E7.e l))) (pullTriple C t) := by
  intro C hC ξ t
  rw [fac_kTab_natural, fac_kTab_natural]
  exact fac_Knat_equiv C hC ξ t

/-- **Lemma F0 (the factor at `φ₀`).** There are coordinates `cf, cg` such that (bridge) the symbol of
`𝒟_𝖳` at `φ₀` is the table, `cg ∘ symDT φ₀ j ∘ cf⁻¹ = Aⱼ`, and (invariance) for every `C` fixing
`φ₀`: `C^*(K₀(ξ)t) = K₀(ξ∘C)(C^*t)`, where `(ξ∘C)_l = Σⱼ ξⱼ Cⱼₗ`.
Proof: bridge = `SymbolBridge.lean` (coefficients on increasing index tuples, lexicographic); invariance:
`kTab` is, entry by entry, the symbol of the formula for `𝒦_𝖳` at `φ₀` (finite sparse check), and that
formula is built from `ι`, `∧`, `∗₀`, `π₇` of 2-forms (`(β + ∗₀(φ₀∧β))/3`), all preserved by `C`.
-/
theorem factor_phi0 :
    ∃ (cf : Alt 3 ≃L[ℝ] V35) (cg : (Alt 4 × Alt 5 × Alt 1) ≃L[ℝ] W63),
      (∀ j (v : V35), cg (symDT stdPhi j (cf.symm v)) = aTab j v) ∧
      ∀ C : E7 ≃L[ℝ] E7, pullAlt (C : E7 →L[ℝ] E7) stdPhi = stdPhi →
        ∀ (ξ : Fin 7 → ℝ) (t : Alt 4 × Alt 5 × Alt 1),
          pullAlt (C : E7 →L[ℝ] E7) (kAt0 cf cg ξ t) =
            kAt0 cf cg (fun l => ∑ j, ξ j * E7.coord j (C (E7.e l))) (pullTriple C t) := by
  refine ⟨sbCf, sbCg, fun j v => ?_, fac_kInv⟩
  exact sb_symbol_coords j v

/-- The coordinates of `factor_phi0`. -/
noncomputable def cf₀ : Alt 3 ≃L[ℝ] V35 := factor_phi0.choose
/-- The coordinates of `factor_phi0`. -/
noncomputable def cg₀ : (Alt 4 × Alt 5 × Alt 1) ≃L[ℝ] W63 := factor_phi0.choose_spec.choose

/-- `K₀(ξ)` at `φ₀` as a continuous linear map on triples. -/
noncomputable def kAt0L (cf : Alt 3 ≃L[ℝ] V35) (cg : (Alt 4 × Alt 5 × Alt 1) ≃L[ℝ] W63)
    (ξ : Fin 7 → ℝ) : (Alt 4 × Alt 5 × Alt 1) →L[ℝ] Alt 3 :=
  (cf.symm : V35 →L[ℝ] Alt 3).comp ((∑ j, ξ j • kTab j).comp (cg : (Alt 4 × Alt 5 × Alt 1) →L[ℝ] W63))

/-- Pull-back of triples as a continuous linear map. -/
noncomputable def pullTripleL (B : E7 →L[ℝ] E7) : (Alt 4 × Alt 5 × Alt 1) →L[ℝ] (Alt 4 × Alt 5 × Alt 1) :=
  (csymCompCLM B).prodMap ((csymCompCLM B).prodMap (csymCompCLM B))

/-- `K_w(eʲ)` in coordinates: transport of `K₀` by the frame `F = frame w`,
`K_w(η) = F^* ∘ K₀(η∘F⁻¹) ∘ (F^*)⁻¹` (`w = F^*φ₀`, `frame_spec`). -/
noncomputable def symKw (w : Alt 3) (j : Fin 7) : W63 →L[ℝ] V35 :=
  (cf₀ : Alt 3 →L[ℝ] V35).comp ((csymCompCLM ((frame w : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)).comp
    ((kAt0L cf₀ cg₀ (fun l => E7.coord j ((frame w).symm (E7.e l)))).comp
      ((pullTripleL (((frame w).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)).comp
        (cg₀.symm : W63 →L[ℝ] (Alt 4 × Alt 5 × Alt 1)))))

/-- `G_w^{ij} = ⟨eⁱ∘F⁻¹, eʲ∘F⁻¹⟩` (the inverse metric of `w`). -/
noncomputable def symGw (w : Alt 3) : Matrix (Fin 7) (Fin 7) ℝ :=
  fun i j => ∑ l, E7.coord i ((frame w).symm (E7.e l)) * E7.coord j ((frame w).symm (E7.e l))

/-- **Lemma F1 (naturality of the symbol under `GL(7)`).** For positive `w`, `A ∈ GL(7)`:
`symDT (A^*w) j (A^*ζ) = A^*(Σₗ (A⁻¹)ⱼₗ symDT w l ζ)` (the symbol of the natural operator
`𝒟_𝖳` at the covector `eʲ∘A⁻¹`). Proof: `dTComponents` of pulled-back constant/linear forms
(`csn_*_pullAlt` lemmas of `ChartSystemAuxNat*.lean` for `starφ`, `opTφ`, `inner2φ`, `inner3φ`;
`mextDeriv` of `p ↦ ξ(p)ζ₀` is `ξ ∧ ζ₀`; `Theta_pullAlt`). -/
theorem symDT_pullAlt (A : E7 ≃L[ℝ] E7) (w : Alt 3) (hw : IsPositive w) (j : Fin 7) (ζ : Alt 3) :
    symDT (pullAlt (A : E7 →L[ℝ] E7) w) j (pullAlt (A : E7 →L[ℝ] E7) ζ) =
      pullTriple A (∑ l, E7.coord j (A.symm (E7.e l)) • symDT w l ζ) := by
  have hw' := fac_isPositive_pull hw A
  have h1 : ∀ (w : Alt 3) (hw : IsPositive w) (j : Fin 7) (ζ : Alt 3),
      symDT w j ζ = csymPhi0 w ((E7.coord j).smulRight ζ) := fun w hw j ζ => csym_symDT_eq hw j ζ
  set Z : E7 →L[ℝ] Alt 3 := ((E7.coord j).comp (A.symm : E7 →L[ℝ] E7)).smulRight ζ with hZ
  have hsum : ∑ l, E7.coord j (A.symm (E7.e l)) • symDT w l ζ = csymPhi0 w Z := by
    simp only [h1 w hw]
    rw [← fac_phi0_sum]
    congr 1
    ext1 v
    simp only [hZ, sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply]
    simp only [← mul_smul]
    rw [← Finset.sum_smul]
    congr 1
    have := congrArg (fun u => E7.coord j (A.symm u)) (E7.eq_sum_e v)
    simp only [map_sum, map_smul, smul_eq_mul] at this
    refine Eq.trans (Finset.sum_congr rfl fun l _ => mul_comm _ _) ?_
    exact this.symm
  rw [hsum, h1 _ hw']
  have hZ' : (E7.coord j).smulRight (pullAlt (A : E7 →L[ℝ] E7) ζ) =
      (csymCompCLM (A : E7 →L[ℝ] E7)).comp (Z.comp (A : E7 →L[ℝ] E7)) := by
    ext1 v
    simp [hZ, csymCompCLM_apply, csym_pullAlt_smul]
  rw [hZ', fac_phi0_pull hw A Z]
  rfl

/-! ### Frame independence and smoothness of `K_w` -/

theorem fac_contDiff_pullTripleL :
    ContDiff ℝ ∞ (fun B : E7 →L[ℝ] E7 => pullTripleL B) := by
  rw [contDiff_clm_apply_iff]
  intro t
  have h4 := (contDiff_clm_apply_iff.1 (csym_contDiff_compCLM 4)) t.1
  have h5 := (contDiff_clm_apply_iff.1 (csym_contDiff_compCLM 5)) t.2.1
  have h1 := (contDiff_clm_apply_iff.1 (csym_contDiff_compCLM 1)) t.2.2
  exact h4.prodMk (h5.prodMk h1)

theorem fac_contDiff_kAt0L :
    ContDiff ℝ ∞ (fun ξ : Fin 7 → ℝ => kAt0L cf₀ cg₀ ξ) := by
  unfold kAt0L
  refine contDiff_const.clm_comp (ContDiff.clm_comp ?_ contDiff_const)
  refine ContDiff.sum fun j _ => ?_
  exact ((contDiff_pi.1 contDiff_id j : ContDiff ℝ ∞ (fun ξ : Fin 7 → ℝ => ξ j))).smul contDiff_const

noncomputable def facKG (j : Fin 7) (a : E7 →L[ℝ] E7) : W63 →L[ℝ] V35 :=
  (cf₀ : Alt 3 →L[ℝ] V35).comp ((csymCompCLM a).comp
    ((kAt0L cf₀ cg₀ (fun l => E7.coord j (Ring.inverse a (E7.e l)))).comp
      ((pullTripleL (Ring.inverse a)).comp (cg₀.symm : W63 →L[ℝ] (Alt 4 × Alt 5 × Alt 1)))))

theorem fac_facKG_smooth (j : Fin 7) (A : E7 ≃L[ℝ] E7) :
    ContDiffAt ℝ ∞ (facKG j) (A : E7 →L[ℝ] E7) := by
  have hi := csym_contDiffAt_ringInv A
  have hxi : ContDiffAt ℝ ∞ (fun a : E7 →L[ℝ] E7 => fun l => E7.coord j (Ring.inverse a (E7.e l)))
      (A : E7 →L[ℝ] E7) := by
    rw [contDiffAt_pi]
    intro l
    exact (E7.coord j).contDiff.contDiffAt.comp _ (hi.clm_apply contDiffAt_const)
  have h2 : ContDiffAt ℝ ∞ (fun a : E7 →L[ℝ] E7 => kAt0L cf₀ cg₀ (fun l => E7.coord j (Ring.inverse a (E7.e l))))
      (A : E7 →L[ℝ] E7) :=
    fac_contDiff_kAt0L.contDiffAt.comp _ hxi
  have h3 : ContDiffAt ℝ ∞ (fun a : E7 →L[ℝ] E7 => pullTripleL (Ring.inverse a)) (A : E7 →L[ℝ] E7) :=
    fac_contDiff_pullTripleL.contDiffAt.comp _ hi
  have h1 : ContDiffAt ℝ ∞ (fun a : E7 →L[ℝ] E7 => (csymCompCLM a : Alt 3 →L[ℝ] Alt 3))
      (A : E7 →L[ℝ] E7) := (csym_contDiff_compCLM 3).contDiffAt
  exact contDiffAt_const.clm_comp (h1.clm_comp (h2.clm_comp (h3.clm_comp contDiffAt_const)))

theorem fac_kAt0L_apply (ξ : Fin 7 → ℝ) (t : Alt 4 × Alt 5 × Alt 1) :
    kAt0L cf₀ cg₀ ξ t = kAt0 cf₀ cg₀ ξ t := by
  simp [kAt0L, kAt0]

theorem fac_kAt0_inv : ∀ C : E7 ≃L[ℝ] E7, pullAlt (C : E7 →L[ℝ] E7) stdPhi = stdPhi →
        ∀ (ξ : Fin 7 → ℝ) (t : Alt 4 × Alt 5 × Alt 1),
          pullAlt (C : E7 →L[ℝ] E7) (kAt0 cf₀ cg₀ ξ t) =
            kAt0 cf₀ cg₀ (fun l => ∑ j, ξ j * E7.coord j (C (E7.e l))) (pullTriple C t) :=
  factor_phi0.choose_spec.choose_spec.2

theorem fac_symKw_frame (j : Fin 7) (A : E7 ≃L[ℝ] E7) :
    symKw (pullAlt (A : E7 →L[ℝ] E7) stdPhi) j = facKG j (A : E7 →L[ℝ] E7) := by
  have hpos : IsPositive (pullAlt (A : E7 →L[ℝ] E7) stdPhi) := ⟨A, rfl⟩
  set w := pullAlt (A : E7 →L[ℝ] E7) stdPhi with hw
  set B := frame w with hB
  have hspec : w = pullAlt (B : E7 →L[ℝ] E7) stdPhi := frame_spec hpos
  have hC0 : pullAlt ((A.symm.trans B : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) G2.phi0 = G2.phi0 := by
    have h1 := hw
    have h2 := hspec
    rw [stdPhi_eq_phi0] at h1 h2
    exact pullAlt_phi0_trans_symm (h1.symm.trans h2)
  set C := A.symm.trans B with hCdef
  have hCs : pullAlt ((C.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) stdPhi = stdPhi := by
    rw [stdPhi_eq_phi0]
    conv_lhs => rw [← hC0]
    exact pullAlt_symm_pullAlt C G2.phi0
  have hBc : ((B : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) = (C : E7 →L[ℝ] E7).comp (A : E7 →L[ℝ] E7) := by
    ext v; simp [hCdef]
  have hBsymm : ((B.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) =
      (A.symm : E7 →L[ℝ] E7).comp (C.symm : E7 →L[ℝ] E7) := by
    ext v; simp [hCdef]
  have hRI : Ring.inverse (A : E7 →L[ℝ] E7) = (A.symm : E7 →L[ℝ] E7) := by
    rw [ContinuousLinearMap.ringInverse_equiv, ContinuousLinearMap.inverse_equiv]
  ext1 x
  simp only [symKw, facKG, ContinuousLinearMap.comp_apply, hRI, fac_kAt0L_apply]
  rw [← hB]
  have e1 : ∀ y, pullTripleL ((B.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) y =
      pullTriple C.symm (pullTriple A.symm y) := by
    intro y
    show pullTriple ((B.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) y = _
    simp only [pullTriple, hBsymm, pullAlt_comp]
  have hξ : (fun l => E7.coord j (B.symm (E7.e l))) =
      fun l => ∑ k, E7.coord j (A.symm (E7.e k)) * E7.coord k (C.symm (E7.e l)) := by
    funext l
    have := congrArg (fun u => E7.coord j (A.symm u)) (E7.eq_sum_e (C.symm (E7.e l)))
    simp only [map_sum, map_smul, smul_eq_mul] at this
    have hb : B.symm (E7.e l) = A.symm (C.symm (E7.e l)) := by simp [hCdef]
    rw [hb, this]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hmain : ∀ y : Alt 3, pullAlt ((B : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
      (pullAlt ((C.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) y) = pullAlt (A : E7 →L[ℝ] E7) y := by
    intro y
    rw [hBc, pullAlt_comp, pullAlt_pullAlt_symm]
  have key : ∀ y : Alt 4 × Alt 5 × Alt 1,
      pullAlt ((B : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
        (kAt0 cf₀ cg₀ (fun l => E7.coord j (B.symm (E7.e l))) (pullTripleL ((B.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) y)) =
      pullAlt (A : E7 →L[ℝ] E7) (kAt0 cf₀ cg₀ (fun l => E7.coord j (A.symm (E7.e l)))
        (pullTriple (A.symm : E7 →L[ℝ] E7) y)) := by
    intro y
    rw [e1, hξ, ← fac_kAt0_inv C.symm hCs (fun l => E7.coord j (A.symm (E7.e l))), hmain]
  simp only [csymCompCLM_apply]
  exact congrArg _ (key _)

/-- **Lemma F2 (smoothness of `K_w`).** Proof: by the invariance half of `factor_phi0`, the formula
of `symKw` gives the same map for every frame of `w` (as `csym_conj_indep`); then
`csym_smooth_of_frame` with `G(A) = cf₀ ∘ A^* ∘ K₀(·∘A⁻¹) ∘ (A⁻¹)^* ∘ cg₀⁻¹`, smooth at every
invertible `A` (`csym_contDiff_compCLM`, `contDiffAt_ringInverse`). -/
theorem symKw_smooth (j : Fin 7) :
    ContDiffOn ℝ ∞ (fun w => symKw w j) {w : Alt 3 | IsPositive w} := by
  exact csym_smooth_of_frame _ (facKG j) (fac_facKG_smooth j) (fac_symKw_frame j)

/-- Smoothness of `G_w`: frame independence (the frames of `w` differ by isometries) and `csym_smooth_of_frame`. -/
theorem fac_symGw_smooth (i j : Fin 7) :
    ContDiffOn ℝ ∞ (fun w => symGw w i j) {w | IsPositive w} := by
  refine csym_smooth_of_frame _ (fun a : E7 →L[ℝ] E7 =>
    ∑ l, E7.coord i (Ring.inverse a (E7.e l)) * E7.coord j (Ring.inverse a (E7.e l))) ?_ ?_
  · intro A
    have h1 := csym_contDiffAt_ringInv A
    refine ContDiffAt.sum (fun l _ => ?_)
    have hev : ∀ (m : Fin 7), ContDiffAt ℝ ∞ (fun a : E7 →L[ℝ] E7 => E7.coord m (Ring.inverse a (E7.e l)))
        (A : E7 →L[ℝ] E7) := by
      intro m
      have h2 : ContDiffAt ℝ ∞ (fun a : E7 →L[ℝ] E7 => Ring.inverse a (E7.e l)) (A : E7 →L[ℝ] E7) :=
        h1.clm_apply contDiffAt_const
      exact (E7.coord m).contDiff.contDiffAt.comp _ h2
    exact (hev i).mul (hev j)
  · intro A
    have hpos : IsPositive (pullAlt (A : E7 →L[ℝ] E7) stdPhi) := ⟨A, rfl⟩
    set w0 := pullAlt (A : E7 →L[ℝ] E7) stdPhi with hw
    set B := frame w0 with hB
    have hBs : w0 = pullAlt (B : E7 →L[ℝ] E7) stdPhi := frame_spec hpos
    have hw0 := hw
    rw [stdPhi_eq_phi0] at hw0 hBs
    have hC := pullAlt_phi0_trans_symm (hw0.symm.trans hBs)
    set C := A.symm.trans B with hCdef
    have hBA : ((B : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) = (C : E7 →L[ℝ] E7).comp (A : E7 →L[ℝ] E7) := by
      ext v; simp [hCdef]
    have hBsymm : ∀ v, B.symm v = A.symm (C.symm v) := by
      intro v; simp [hCdef]
    have hiso : ∀ v, ‖C.symm v‖ = ‖v‖ := by
      intro v
      have := norm_apply_of_pullAlt_phi0 C hC (C.symm v)
      simpa using this.symm
    have hinv : Ring.inverse (A : E7 →L[ℝ] E7) = (A.symm : E7 →L[ℝ] E7) := by
      rw [ContinuousLinearMap.ringInverse_equiv, ContinuousLinearMap.inverse_equiv]
    show ∑ l, E7.coord i (B.symm (E7.e l)) * E7.coord j (B.symm (E7.e l)) = _
    simp only [hBsymm, hinv]
    have := fac_orth_sum C.symm hiso ((E7.coord i).comp (A.symm : E7 →L[ℝ] E7))
      ((E7.coord j).comp (A.symm : E7 →L[ℝ] E7))
    simpa using this

/-- **Lemma F3 (the inverse metric).** `G_w` is smooth on positive forms, symmetric, and uniformly
elliptic on admissible sets. Proof: frame independence (`csym_stab_isom`: frames differ by
isometries), `csym_smooth_of_frame`; symmetry by definition; ellipticity: `ξᵀG_wξ = |ξ∘F⁻¹|²`
and the metric bounds `C⁻¹|v|² ≤ |Fv|² ≤ C|v|²` give `C⁻¹|ξ|² ≤ ξᵀG_wξ ≤ C|ξ|²`.
-/
theorem symGw_props :
    (∀ i j, ContDiffOn ℝ ∞ (fun w => symGw w i j) {w | IsPositive w}) ∧
    (∀ w, IsPositive w → ∀ i j, symGw w i j = symGw w j i) ∧
    ∀ C : ℝ, ∃ Λ : ℝ, 0 < Λ ∧ ∀ w : Alt 3, IsPositive w →
      (∀ v : E7, C⁻¹ * ‖v‖ ^ 2 ≤ ‖frame w v‖ ^ 2 ∧ ‖frame w v‖ ^ 2 ≤ C * ‖v‖ ^ 2) →
      ∀ ξ : Fin 7 → ℝ, Λ⁻¹ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, symGw w i j * ξ i * ξ j ∧
        ∑ i, ∑ j, symGw w i j * ξ i * ξ j ≤ Λ * ∑ i, ξ i ^ 2 := by
  refine ⟨fac_symGw_smooth, ?_, ?_⟩
  · intro w _ i j
    simp only [symGw]
    exact Finset.sum_congr rfl (fun l _ => mul_comm _ _)
  · intro C
    refine ⟨|C| + |C⁻¹| + 1, by positivity, ?_⟩
    intro w hw hF ξ
    set F := frame w
    have hCpos : 0 < C := by
      have h1 := (hF (E7.e 0)).2
      have h2 : 0 < ‖F (E7.e 0)‖ := by
        rw [norm_pos_iff]
        intro h0
        have := F.injective (h0.trans (map_zero F).symm)
        have h3 := congrArg (E7.coord 0) this
        simp at h3
      by_contra hneg
      push Not at hneg
      nlinarith [sq_nonneg ‖E7.e 0‖, sq_pos_of_pos h2]
    have hup : ∀ u : E7, ‖F.symm u‖ ^ 2 ≤ C * ‖u‖ ^ 2 := by
      intro u
      have := (hF (F.symm u)).1
      simp only [ContinuousLinearEquiv.apply_symm_apply] at this
      rwa [inv_mul_le_iff₀ hCpos] at this
    have hlo : ∀ x : E7, ‖F x‖ ^ 2 ≤ C * ‖x‖ ^ 2 := fun x => (hF x).2
    have hq : ∑ i, ∑ j, symGw w i j * ξ i * ξ j = ∑ l, (∑ i, ξ i * E7.coord i (F.symm (E7.e l))) ^ 2 :=
      fac_quad (fun i l => E7.coord i (F.symm (E7.e l))) ξ
    have hb := fac_bounds F.symm C hCpos hup (by simpa using hlo) ξ
    rw [hq]
    have hs : 0 ≤ ∑ i, ξ i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hc1 : C ≤ |C| + |C⁻¹| + 1 := by nlinarith [le_abs_self C, abs_nonneg C⁻¹]
    have hc2 : (|C| + |C⁻¹| + 1)⁻¹ ≤ C⁻¹ := inv_anti₀ hCpos hc1
    exact ⟨le_trans (mul_le_mul_of_nonneg_right hc2 hs) hb.1,
      le_trans hb.2 (mul_le_mul_of_nonneg_right hc1 hs)⟩

/-! ### Bookkeeping for the factor identity -/

theorem fac_tab_anticomm (k l : Fin 7) (u : V35) :
    kTab k (aTab l u) + kTab l (aTab k u) = (2 * (if k = l then (1 : ℝ) else 0)) • u := by
  have hM : (Matrix.of fun (a : Fin 35) (m : Fin 63) => ((dTFactor k a m : ℚ) : ℝ)) *
        (Matrix.of fun (m : Fin 63) (b : Fin 35) => ((dTSymbol l m b : ℚ) : ℝ)) +
      (Matrix.of fun (a : Fin 35) (m : Fin 63) => ((dTFactor l a m : ℚ) : ℝ)) *
        (Matrix.of fun (m : Fin 63) (b : Fin 35) => ((dTSymbol k m b : ℚ) : ℝ)) =
      (2 * (if k = l then (1 : ℝ) else 0)) • (1 : Matrix (Fin 35) (Fin 35) ℝ) := by
    ext a b
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    have := congrArg (fun q : ℚ => (q : ℝ)) (dT_dirac_factor k l a b)
    simp only [Rat.cast_sum, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat] at this
    rw [← Finset.sum_add_distrib, this]
    simp only [G2.dl, dl35]
    by_cases hkl : k = l <;> by_cases hab : a = b <;> simp [hkl, hab]
  simp only [kTab, aTab, LinearMap.coe_toContinuousLinearMap']
  rw [Matrix.toLpLin_apply, Matrix.toLpLin_apply, Matrix.toLpLin_apply, Matrix.toLpLin_apply]
  ext a
  have hx := congrFun (congrArg (fun M : Matrix (Fin 35) (Fin 35) ℝ => Matrix.mulVec M u.ofLp) hM) a
  simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.add_apply, Pi.smul_apply] at hx
  by_cases hkl : k = l
  · simp only [hkl, ite_true] at hx ⊢
    simpa [two_mul, two_smul] using hx
  · simp only [hkl, ite_false] at hx ⊢
    simpa using hx

noncomputable def facQ (ξ η : Fin 7 → ℝ) (u : V35) : V35 :=
  ∑ k, ξ k • kTab k (∑ l, η l • aTab l u)

theorem fac_Q_sym (ξ η : Fin 7 → ℝ) (u : V35) :
    facQ ξ η u + facQ η ξ u = (2 * ∑ l, ξ l * η l) • u := by
  have e1 : ∀ ξ η : Fin 7 → ℝ, facQ ξ η u = ∑ k, ∑ l, (ξ k * η l) • kTab k (aTab l u) := by
    intro ξ η
    unfold facQ
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [e1, e1 η ξ]
  have e2 : ∑ k, ∑ l, (η k * ξ l) • kTab k (aTab l u) = ∑ k, ∑ l, (ξ k * η l) • kTab l (aTab k u) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm]
  rw [e2, ← Finset.sum_add_distrib]
  have e3 : ∀ k, ∑ l, (ξ k * η l) • kTab k (aTab l u) + ∑ l, (ξ k * η l) • kTab l (aTab k u) =
      (2 * (ξ k * η k)) • u := by
    intro k
    rw [← Finset.sum_add_distrib]
    have : ∀ l, (ξ k * η l) • kTab k (aTab l u) + (ξ k * η l) • kTab l (aTab k u) =
        (ξ k * η l * (2 * (if k = l then (1 : ℝ) else 0))) • u := by
      intro l
      rw [← smul_add, fac_tab_anticomm, smul_smul]
    simp only [this]
    rw [Finset.sum_eq_single k]
    · simp [mul_comm, mul_assoc]
    · intro l _ hl; simp [Ne.symm hl]
    · intro h; exact absurd (Finset.mem_univ k) h
  simp only [e3]
  rw [← Finset.sum_smul, Finset.mul_sum]

theorem fac_symKw_apply (w : Alt 3) (j : Fin 7) (y : W63) :
    symKw w j y = cf₀ (pullAlt ((frame w : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
      (kAt0 cf₀ cg₀ (fun l => E7.coord j ((frame w).symm (E7.e l)))
        (pullTriple ((frame w).symm : E7 →L[ℝ] E7) (cg₀.symm y)))) := by
  simp only [symKw, ContinuousLinearMap.comp_apply, fac_kAt0L_apply, csymCompCLM_apply]
  rfl

theorem fac_bridge (j : Fin 7) (v : V35) : cg₀ (symDT stdPhi j (cf₀.symm v)) = aTab j v :=
  factor_phi0.choose_spec.choose_spec.1 j v

theorem fac_stdPhi_pos : IsPositive stdPhi := ⟨ContinuousLinearEquiv.refl ℝ E7, by simp⟩

/-- **Lemma F4 (the factor identity at every positive `w`).** With `Aⱼ = cg₀ ∘ symDT w j ∘ cf₀⁻¹`:
`K_w(eⁱ)Aⱼ + K_w(eʲ)Aᵢ = 2G_w^{ij} Id`. Proof: write `w = F^*φ₀`, `cf₀⁻¹v = F^*ζ`; `symDT_pullAlt`
moves `A_w(eʲ)` to `F^* A₀(eʲ∘F⁻¹)`; the bridge half of `factor_phi0` turns `A₀` into the table;
`dT_dirac_factor_covector` (polarised: `K₀(ξ)A₀(η) + K₀(η)A₀(ξ) = 2⟨ξ,η⟩`) with
`ξ = eⁱ∘F⁻¹`, `η = eʲ∘F⁻¹`. -/
theorem symKw_factor (w : Alt 3) (hw : IsPositive w) (i j : Fin 7) (v : V35) :
    symKw w i (cg₀ (symDT w j (cf₀.symm v))) + symKw w j (cg₀ (symDT w i (cf₀.symm v))) =
      (2 * symGw w i j) • v := by
  set F := frame w with hF
  have hspec : w = pullAlt (F : E7 →L[ℝ] E7) stdPhi := frame_spec hw
  set ζ0 : Alt 3 := pullAlt ((F.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (cf₀.symm v) with hζ0
  have hζ : cf₀.symm v = pullAlt (F : E7 →L[ℝ] E7) ζ0 := by
    rw [hζ0, pullAlt_pullAlt_symm]
  set u : V35 := cf₀ ζ0 with hu
  have hζu : ζ0 = cf₀.symm u := by simp [hu]
  -- general computation for the two indices
  have key : ∀ i j : Fin 7, symKw w i (cg₀ (symDT w j (cf₀.symm v))) =
      cf₀ (pullAlt (F : E7 →L[ℝ] E7) (cf₀.symm (facQ (fun l => E7.coord i (F.symm (E7.e l)))
        (fun l => E7.coord j (F.symm (E7.e l))) u))) := by
    intro i j
    have h1 : symDT w j (cf₀.symm v) = pullTriple F (∑ l, E7.coord j (F.symm (E7.e l)) • symDT stdPhi l ζ0) := by
      conv_lhs => rw [hspec, hζ]
      exact symDT_pullAlt F stdPhi fac_stdPhi_pos j ζ0
    set T := ∑ l, E7.coord j (F.symm (E7.e l)) • symDT stdPhi l ζ0 with hT
    rw [fac_symKw_apply, h1]
    have h2 : pullTriple ((F.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (cg₀.symm (cg₀ (pullTriple (F : E7 →L[ℝ] E7) T))) = T := by
      rw [ContinuousLinearEquiv.symm_apply_apply]
      simp only [pullTriple, pullAlt_symm_pullAlt]
    rw [← hF, h2]
    have hcg : cg₀ T = ∑ l, E7.coord j (F.symm (E7.e l)) • aTab l u := by
      rw [hT, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, hζu, fac_bridge]
    have hk : kAt0 cf₀ cg₀ (fun l => E7.coord i (F.symm (E7.e l))) T =
        cf₀.symm (facQ (fun l => E7.coord i (F.symm (E7.e l))) (fun l => E7.coord j (F.symm (E7.e l))) u) := by
      unfold kAt0 facQ
      rw [hcg]
    rw [hk]
  rw [key i j, key j i, ← map_add, ← csym_pullAlt_add, ← map_add, fac_Q_sym]
  have hG : ∑ l, E7.coord i (F.symm (E7.e l)) * E7.coord j (F.symm (E7.e l)) = symGw w i j := rfl
  rw [hG, map_smul, csym_pullAlt_smul, map_smul, ← hζu, ← hζ]
  simp

/-- **`exists_dirac_factor`, from the lemmas F0–F4.** -/
theorem exists_dirac_factor' :
    ∃ (cf : Alt 3 ≃L[ℝ] EuclideanSpace ℝ (Fin 35))
      (cg : (Alt 4 × Alt 5 × Alt 1) ≃L[ℝ] EuclideanSpace ℝ (Fin 63))
      (symK : Alt 3 → Fin 7 → (EuclideanSpace ℝ (Fin 63) →L[ℝ] EuclideanSpace ℝ (Fin 35)))
      (symG : Alt 3 → Matrix (Fin 7) (Fin 7) ℝ),
      (∀ j, ContDiffOn ℝ ∞ (fun w => symK w j) {w | IsPositive w}) ∧
      (∀ i j, ContDiffOn ℝ ∞ (fun w => symG w i j) {w | IsPositive w}) ∧
      (∀ w, IsPositive w → ∀ i j, symG w i j = symG w j i) ∧
      (∀ w, IsPositive w → ∀ i j (v : EuclideanSpace ℝ (Fin 35)),
        symK w i (cg (symDT w j (cf.symm v))) + symK w j (cg (symDT w i (cf.symm v))) =
          (2 * symG w i j) • v) ∧
      ∀ C : ℝ, ∃ Λ : ℝ, 0 < Λ ∧ ∀ w : Alt 3, IsPositive w →
        (∀ v : E7, C⁻¹ * ‖v‖ ^ 2 ≤ ‖frame w v‖ ^ 2 ∧ ‖frame w v‖ ^ 2 ≤ C * ‖v‖ ^ 2) →
        ∀ ξ : Fin 7 → ℝ, Λ⁻¹ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, symG w i j * ξ i * ξ j ∧
          ∑ i, ∑ j, symG w i j * ξ i * ξ j ≤ Λ * ∑ i, ξ i ^ 2 := by
  obtain ⟨hGs, hGsym, hGb⟩ := symGw_props
  exact ⟨cf₀, cg₀, symKw, symGw, symKw_smooth, hGs, hGsym, symKw_factor, hGb⟩

end Existence
end EinsteinSmallDiameter
