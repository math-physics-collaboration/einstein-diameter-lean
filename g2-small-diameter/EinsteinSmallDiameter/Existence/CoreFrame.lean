import EinsteinSmallDiameter.Existence.CoreModelForm
import EinsteinSmallDiameter.Existence.CoreFrameAux

/-!
# The adapted frame of `φ_N` and the frame-defined operators at `φ_N`

At `p = (x, y)` let `F = (f₀, I₀f₀, I₁f₀, I₂f₀)` be the adapted `g_y`-orthonormal basis of `T_yY`
(`exists_adaptedBasis`) and `c₀,…,c₆` the coordinates `(x¹,x²,x³,f⁰,…,f³)` of a tangent vector of
`ℝ³ × Y` (`adaptedCoords`). The adapted map `Ξ_p` (`adaptedMap`) has `(Ξ_p u)ⱼ = sⱼ c_{πj}(u)`,
`π = (0,1,3,5,4,6,2)`, `s = (1,1,1,1,−1,−1,−1)`, and `φ_N = Ξ_p^*φ₀` (`phiN_eq_pullAlt_adaptedMap`).
Consequences (all frame-defined operators at `φ_N` are the standard ones transported by `Ξ_p`):
`formNorm_phiN`, `Theta_phiN_apply` (table of `ψ_N`), `transport_phiN` (for `π₁`, `π₇`, `𝖲`, `𝖳`,
`inner3φ`), `starφ_phiN`.

Exact tables: in the coordinates `(x¹,x²,x³,f⁰,…,f³)`
(0-based `0..6`), `φ_N = e⁰¹² + e⁰³⁴ − e⁰⁵⁶ + e¹³⁵ + e¹⁴⁶ + e²³⁶ − e²⁴⁵`,
`ψ_N = e⁰¹³⁶ − e⁰¹⁴⁵ − e⁰²³⁵ − e⁰²⁴⁶ + e¹²³⁴ − e¹²⁵⁶ − e³⁴⁵⁶ = vol_Y + Σ dx^{jk} ∧ Wᵢ` (`(ijk)` cyclic,
`vol_Y = −f⁰¹²³` the volume form of AH2's orientation, since `Wᵢ ∧ Wᵢ = −2f⁰¹²³`),
`vol_{φ_N} = −e⁰¹²³⁴⁵⁶ = dx¹²³ ∧ vol_Y`, and on all basis 3-forms
`∗_N(dx^I ∧ β) = (−1)^{q(3−k)} ∗_{ℝ³}(dx^I) ∧ ∗_Y β` (`k = |I|`, `q = deg β`).
-/

open scoped ContDiff Manifold Topology InnerProductSpace
open Set Bundle

namespace EinsteinSmallDiameter
namespace Existence
namespace CoreFrame

open Construction

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (Y : CoreY)

/-- **Lemma (copy of the first half of `phiN_positive`).** At every `y` there is a
`g_y`-orthonormal basis `F` of `T_yY` in which `W₀ = f⁰¹ − f²³`, `W₁ = f⁰² + f¹³`, `W₂ = f⁰³ − f¹²`.
Proof: exactly the steps of `phiN_positive` up to `inner_J_expand` (`hW`, `hs`, `hq`,
`anticomm_of_quat`, `hwed`, `sq_eq_neg_one`, `frame_table`, `basisOfOrthonormalOfCardEqFinrank`),
then `W_eq_inner`. -/
theorem exists_adaptedBasis (y : Y.ah.Y) :
    ∃ F : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ y), ∀ u z : TangentSpace 𝓘₄ y,
      (Y.ah.W 0).val y ![u, z] = ⟪F 0, u⟫_ℝ * ⟪F 1, z⟫_ℝ - ⟪F 1, u⟫_ℝ * ⟪F 0, z⟫_ℝ -
          ⟪F 2, u⟫_ℝ * ⟪F 3, z⟫_ℝ + ⟪F 3, u⟫_ℝ * ⟪F 2, z⟫_ℝ ∧
      (Y.ah.W 1).val y ![u, z] = ⟪F 0, u⟫_ℝ * ⟪F 2, z⟫_ℝ + ⟪F 1, u⟫_ℝ * ⟪F 3, z⟫_ℝ -
          ⟪F 2, u⟫_ℝ * ⟪F 0, z⟫_ℝ - ⟪F 3, u⟫_ℝ * ⟪F 1, z⟫_ℝ ∧
      (Y.ah.W 2).val y ![u, z] = ⟪F 0, u⟫_ℝ * ⟪F 3, z⟫_ℝ - ⟪F 1, u⟫_ℝ * ⟪F 2, z⟫_ℝ +
          ⟪F 2, u⟫_ℝ * ⟪F 1, z⟫_ℝ - ⟪F 3, u⟫_ℝ * ⟪F 0, z⟫_ℝ := by
  classical
  let J : Fin 3 → (TangentSpace 𝓘(ℝ, E4) y →L[ℝ] TangentSpace 𝓘(ℝ, E4) y) := fun i => Y.ah.I i y
  have hW : ∀ i (u v : TangentSpace 𝓘(ℝ, E4) y), (Y.ah.W i).val y ![u, v] = ⟪J i u, v⟫_ℝ :=
    fun i u v => Y.ah.W_eq_inner i y u v
  have hs : ∀ i (u v : TangentSpace 𝓘(ℝ, E4) y), ⟪J i u, v⟫_ℝ = -⟪J i v, u⟫_ℝ := by
    intro i u v; rw [← hW, ← hW]; exact alt2_swap _ v u
  have hq : ∀ v, J 0 (J 1 v) = -J 2 v := fun v => by
    have := congrArg (fun L => L v) (Y.ah.I_quat y); simpa [J] using this
  have ha := anticomm_of_quat (hs 0) (hs 1) (hs 2) hq
  have h4 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E4) y) = 4 := by
    show Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4; simp
  let b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E4) y) :=
    (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E4) y)).reindex (finCongr h4)
  set s := TauCeti.riemannianVolumeForm Y.ah.orientation y b with hsdef
  have hs1 : s = 1 ∨ s = -1 := by
    have := TauCeti.abs_riemannianVolumeForm_apply_orthonormal Y.ah.orientation y b
    exact abs_eq zero_le_one |>.1 this
  have hwed : ∀ i j, (Y.ah.W i).val y ![b 0, b 1] * (Y.ah.W j).val y ![b 2, b 3] +
      (Y.ah.W i).val y ![b 2, b 3] * (Y.ah.W j).val y ![b 0, b 1] -
      (Y.ah.W i).val y ![b 0, b 2] * (Y.ah.W j).val y ![b 1, b 3] -
      (Y.ah.W i).val y ![b 1, b 3] * (Y.ah.W j).val y ![b 0, b 2] +
      (Y.ah.W i).val y ![b 0, b 3] * (Y.ah.W j).val y ![b 1, b 2] +
      (Y.ah.W i).val y ![b 1, b 2] * (Y.ah.W j).val y ![b 0, b 3] =
        (if i = j then (2 : ℝ) else 0) * s := by
    intro i j
    have e := TauCeti.SmoothForm.wedge_apply (Y.ah.W i) (Y.ah.W j) y (fun k : Fin (2 + 2) => b k)
    rw [Y.ah.W_wedge i j y] at e
    have c1 : ∀ σ : Equiv.Perm (Fin (2 + 2)),
        (fun k : Fin 2 => b (σ (Fin.castAdd 2 k))) = ![b (σ 0), b (σ 1)] := by
      intro σ; funext k; fin_cases k <;> rfl
    have c2 : ∀ σ : Equiv.Perm (Fin (2 + 2)),
        (fun k : Fin 2 => b (σ (Fin.natAdd 2 k))) = ![b (σ 2), b (σ 3)] := by
      intro σ; funext k; fin_cases k <;> rfl
    simp only [c1, c2, Units.smul_def] at e
    rw [wedge22_sum ((Y.ah.W i).val y) ((Y.ah.W j).val y) (fun k => b k)] at e
    have hsv : TauCeti.riemannianVolumeForm Y.ah.orientation y (fun k => b k) = s := rfl
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, Nat.factorial, hsv] at e
    norm_num at e
    split_ifs at e ⊢ <;> linarith
  have hm : ∀ i x z, matOf (J i) b x z = (Y.ah.W i).val y ![b x, b z] :=
    fun i x z => (hW i _ _).symm
  have w00 := hwed 0 0; have w11 := hwed 1 1; have w01 := hwed 0 1
  simp only [if_true, show ((0 : Fin 3) = 1) = False by decide, if_false] at w00 w11 w01
  obtain ⟨h0, h1⟩ := sq_eq_neg_one b (hs 0) (hs 1) ha hs1
    (by simp only [hm]; linarith) (by simp only [hm]; linarith) (by simp only [hm]; linarith)
  have hb0 : ‖b 0‖ = 1 := b.orthonormal.1 0
  have hon := frame_table (hs 0) (hs 1) (hs 2) hq h0 h1 ha (b 0) hb0
  let F : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E4) y) :=
    (basisOfOrthonormalOfCardEqFinrank hon (by simp [h4])).toOrthonormalBasis
      (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact hon)
  have hF : ⇑F = ![b 0, J 0 (b 0), J 1 (b 0), J 2 (b 0)] := by
    simp only [F, Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
  refine ⟨F, fun u z => ?_⟩
  refine ⟨(hW 0 _ _).trans (inner_J_expand hq h0 h1 ha (b 0) F hF u z).1,
    (hW 1 _ _).trans (inner_J_expand hq h0 h1 ha (b 0) F hF u z).2.1,
    (hW 2 _ _).trans (inner_J_expand hq h0 h1 ha (b 0) F hF u z).2.2⟩

/-- The adapted orthonormal basis of `T_yY` (a choice). -/
noncomputable def adaptedBasis (y : Y.ah.Y) : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ y) :=
  (exists_adaptedBasis Y y).choose

/-- The adapted coordinates `(x¹,x²,x³,f⁰,…,f³)` of a tangent vector of `ℝ³ × Y` at `p`. -/
noncomputable def adaptedCoords (p : E3 × Y.ah.Y) (j : Fin 7) (u : E7) : ℝ :=
  if h : (j : ℕ) < 3 then (e37.symm u).1 ⟨j, h⟩
  else ⟪adaptedBasis Y p.2 ⟨j - 3, by have := j.2; omega⟩, ((e37.symm u).2 : TangentSpace 𝓘₄ p.2)⟫_ℝ

/-- The adapted map `Ξ_p`, `(Ξ_p u)ⱼ = sⱼ c_{πj}(u)` (as a plain function). -/
noncomputable def adaptedFun (p : E3 × Y.ah.Y) (u : E7) : E7 :=
  E7.ofFun fun j => signN j * adaptedCoords Y p (permN j) u

/-- `adaptedCoords` is additive. -/
theorem adaptedCoords_add (p : E3 × Y.ah.Y) (j : Fin 7) (u v : E7) :
    adaptedCoords Y p j (u + v) = adaptedCoords Y p j u + adaptedCoords Y p j v := by
  unfold adaptedCoords
  split_ifs
  · simp
  · simp only [map_add, Prod.snd_add]
    exact inner_add_right _ _ _

/-- `adaptedCoords` is homogeneous. -/
theorem adaptedCoords_smul (p : E3 × Y.ah.Y) (j : Fin 7) (r : ℝ) (u : E7) :
    adaptedCoords Y p j (r • u) = r * adaptedCoords Y p j u := by
  unfold adaptedCoords
  split_ifs
  · simp
  · simp only [map_smul, Prod.smul_snd]
    exact inner_smul_right _ _ _

/-- A vector all of whose adapted coordinates vanish is zero. -/
theorem adaptedCoords_eq_zero (p : E3 × Y.ah.Y) (u : E7)
    (hu : ∀ j, adaptedCoords Y p j u = 0) : u = 0 := by
  have hx : (e37.symm u).1 = 0 := by
    ext k
    have := hu ⟨k, by omega⟩
    simpa [adaptedCoords] using this
  have hz : ((e37.symm u).2 : TangentSpace 𝓘₄ p.2) = 0 := by
    have hr := (adaptedBasis Y p.2).sum_repr' ((e37.symm u).2 : TangentSpace 𝓘₄ p.2)
    have h' : ∀ a, ⟪adaptedBasis Y p.2 a, ((e37.symm u).2 : TangentSpace 𝓘₄ p.2)⟫_ℝ = 0 := by
      intro a
      have := hu ⟨a + 3, by omega⟩
      simpa [adaptedCoords] using this
    rw [Finset.sum_eq_zero (fun a _ => by rw [h' a, zero_smul])] at hr
    exact hr.symm
  have h2 : e37.symm u = 0 := Prod.ext hx hz
  simpa using h2

/-- **Lemma.** `Ξ_p` is linear (each coordinate is: `e37.symm`, `EuclideanSpace` coordinates
and `inner` are linear) and injective (all coordinates `0` ⇒ `(e37⁻¹u).1 = 0` and
`(e37⁻¹u).2 = 0` by `OrthonormalBasis.sum_repr'`; as in `phiN_positive`). -/
theorem adaptedFun_linear_injective (p : E3 × Y.ah.Y) :
    ∃ ℓ : E7 →ₗ[ℝ] E7, ⇑ℓ = adaptedFun Y p ∧ Function.Injective ℓ := by
  let ℓ : E7 →ₗ[ℝ] E7 :=
    { toFun := adaptedFun Y p
      map_add' := fun u v => by
        ext j; simp [adaptedFun, mul_add, adaptedCoords_add]
      map_smul' := fun r u => by
        ext j; simp [adaptedFun, adaptedCoords_smul]; ring }
  refine ⟨ℓ, rfl, ?_⟩
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  apply adaptedCoords_eq_zero Y p
  have h : ∀ j, signN j * adaptedCoords Y p (permN j) u = 0 := fun j => by
    have := congrArg (E7.coord j) hu
    simpa [ℓ, adaptedFun] using this
  intro j
  fin_cases j
  · simpa [signN, permN] using h 0
  · simpa [signN, permN] using h 1
  · simpa [signN, permN] using h 6
  · simpa [signN, permN] using h 2
  · simpa [signN, permN] using h 4
  · simpa [signN, permN] using h 3
  · simpa [signN, permN] using h 5

/-- The adapted map `Ξ_p` as a linear automorphism of `E7`. -/
noncomputable def adaptedMap (p : E3 × Y.ah.Y) : E7 ≃L[ℝ] E7 :=
  (LinearEquiv.ofInjectiveEndo _ (adaptedFun_linear_injective Y p).choose_spec.2).toContinuousLinearEquiv

/-- `Ξ_p u = adaptedFun Y p u`. -/
theorem adaptedMap_apply (p : E3 × Y.ah.Y) (u : E7) : adaptedMap Y p u = adaptedFun Y p u := by
  show (adaptedFun_linear_injective Y p).choose u = _
  rw [(adaptedFun_linear_injective Y p).choose_spec.1]

/-- The defining property of `adaptedBasis` (from `exists_adaptedBasis`). -/
theorem adaptedBasis_spec (y : Y.ah.Y) (u z : TangentSpace 𝓘₄ y) :
    let F := adaptedBasis Y y;
      (Y.ah.W 0).val y ![u, z] = ⟪F 0, u⟫_ℝ * ⟪F 1, z⟫_ℝ - ⟪F 1, u⟫_ℝ * ⟪F 0, z⟫_ℝ -
          ⟪F 2, u⟫_ℝ * ⟪F 3, z⟫_ℝ + ⟪F 3, u⟫_ℝ * ⟪F 2, z⟫_ℝ ∧
      (Y.ah.W 1).val y ![u, z] = ⟪F 0, u⟫_ℝ * ⟪F 2, z⟫_ℝ + ⟪F 1, u⟫_ℝ * ⟪F 3, z⟫_ℝ -
          ⟪F 2, u⟫_ℝ * ⟪F 0, z⟫_ℝ - ⟪F 3, u⟫_ℝ * ⟪F 1, z⟫_ℝ ∧
      (Y.ah.W 2).val y ![u, z] = ⟪F 0, u⟫_ℝ * ⟪F 3, z⟫_ℝ - ⟪F 1, u⟫_ℝ * ⟪F 2, z⟫_ℝ +
          ⟪F 2, u⟫_ℝ * ⟪F 1, z⟫_ℝ - ⟪F 3, u⟫_ℝ * ⟪F 0, z⟫_ℝ :=
  (exists_adaptedBasis Y y).choose_spec u z

/-- **Lemma (the second half of `phiN_positive`, with `adaptedBasis`).**
`φ_N = Ξ_p^*φ₀`. Proof: as the `hw` part of `phiN_positive` (`wedge111_apply`, `wedge12_apply`,
`dxN_apply`, `WN_apply`, `exists_adaptedBasis` for the `Wᵢ`), then `isPositive_of_phiNCoord`'s
final computation (`elemForm_apply3`, `E7.coord_ofFun`, `ring`) with `adaptedMap_apply`. -/
theorem phiN_eq_pullAlt_adaptedMap (p : E3 × Y.ah.Y) :
    phiN Y p = pullAlt (adaptedMap Y p : E7 →L[ℝ] E7) stdPhi := by
  have hdx0 : ∀ w : E7, atPoint (dxN Y 0) p ![w] = adaptedCoords Y p 0 w := fun w => by
    rw [dxN_apply]; simp [adaptedCoords]
  have hdx1 : ∀ w : E7, atPoint (dxN Y 1) p ![w] = adaptedCoords Y p 1 w := fun w => by
    rw [dxN_apply]; simp [adaptedCoords]
  have hdx2 : ∀ w : E7, atPoint (dxN Y 2) p ![w] = adaptedCoords Y p 2 w := fun w => by
    rw [dxN_apply]; simp [adaptedCoords]
  have c3 : ∀ (w : E7), adaptedCoords Y p 3 w =
      ⟪adaptedBasis Y p.2 0, ((e37.symm w).2 : TangentSpace 𝓘₄ p.2)⟫_ℝ := fun w => by
    simp [adaptedCoords]
  have c4 : ∀ (w : E7), adaptedCoords Y p 4 w =
      ⟪adaptedBasis Y p.2 1, ((e37.symm w).2 : TangentSpace 𝓘₄ p.2)⟫_ℝ := fun w => by
    simp [adaptedCoords]
  have c5 : ∀ (w : E7), adaptedCoords Y p 5 w =
      ⟪adaptedBasis Y p.2 2, ((e37.symm w).2 : TangentSpace 𝓘₄ p.2)⟫_ℝ := fun w => by
    simp [adaptedCoords]
  have c6 : ∀ (w : E7), adaptedCoords Y p 6 w =
      ⟪adaptedBasis Y p.2 3, ((e37.symm w).2 : TangentSpace 𝓘₄ p.2)⟫_ℝ := fun w => by
    simp [adaptedCoords]
  have hW0 : ∀ w z : E7, atPoint (WN Y 0) p ![w, z] =
      adaptedCoords Y p 3 w * adaptedCoords Y p 4 z - adaptedCoords Y p 4 w * adaptedCoords Y p 3 z
      - adaptedCoords Y p 5 w * adaptedCoords Y p 6 z + adaptedCoords Y p 6 w * adaptedCoords Y p 5 z := by
    intro w z
    rw [WN_apply]
    refine ((adaptedBasis_spec Y p.2 ((e37.symm w).2) ((e37.symm z).2)).1).trans ?_
    simp only [c3, c4, c5, c6]
  have hW1 : ∀ w z : E7, atPoint (WN Y 1) p ![w, z] =
      adaptedCoords Y p 3 w * adaptedCoords Y p 5 z + adaptedCoords Y p 4 w * adaptedCoords Y p 6 z
      - adaptedCoords Y p 5 w * adaptedCoords Y p 3 z - adaptedCoords Y p 6 w * adaptedCoords Y p 4 z := by
    intro w z
    rw [WN_apply]
    refine ((adaptedBasis_spec Y p.2 ((e37.symm w).2) ((e37.symm z).2)).2.1).trans ?_
    simp only [c3, c4, c5, c6]
  have hW2 : ∀ w z : E7, atPoint (WN Y 2) p ![w, z] =
      adaptedCoords Y p 3 w * adaptedCoords Y p 6 z - adaptedCoords Y p 4 w * adaptedCoords Y p 5 z
      + adaptedCoords Y p 5 w * adaptedCoords Y p 4 z - adaptedCoords Y p 6 w * adaptedCoords Y p 3 z := by
    intro w z
    rw [WN_apply]
    refine ((adaptedBasis_spec Y p.2 ((e37.symm w).2) ((e37.symm z).2)).2.2).trans ?_
    simp only [c3, c4, c5, c6]
  have key : ∀ w : Alt 3, w = phiN Y p → ∀ u v t : E7, w ![u, v, t] = phiNCoord (fun j => adaptedCoords Y p j u)
      (fun j => adaptedCoords Y p j v) (fun j => adaptedCoords Y p j t) := by
    intro w hw u v t
    subst hw
    simp only [phiN, Fin.sum_univ_three, ContinuousAlternatingMap.add_apply]
    rw [wedge111_apply, wedge12_apply, wedge12_apply, wedge12_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, hdx0, hdx1, hdx2, hW0, hW1, hW2]
    simp only [phiNCoord, det3]
    ring
  suffices hfin : ∀ w : Alt 3, w = phiN Y p → w = pullAlt (adaptedMap Y p : E7 →L[ℝ] E7) stdPhi from
    hfin _ rfl
  intro w hw
  ext v
  have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
  rw [hv]
  refine (key w hw _ _ _).trans ?_
  rw [pullAlt_apply]
  have h3 : (fun i => (adaptedMap Y p : E7 →L[ℝ] E7) (![v 0, v 1, v 2] i)) =
      ![(adaptedMap Y p : E7 →L[ℝ] E7) (v 0), (adaptedMap Y p : E7 →L[ℝ] E7) (v 1),
        (adaptedMap Y p : E7 →L[ℝ] E7) (v 2)] := by
    funext i; fin_cases i <;> rfl
  rw [h3]
  have hΞ : ∀ u, (adaptedMap Y p : E7 →L[ℝ] E7) u =
      E7.ofFun (fun j => signN j * adaptedCoords Y p (permN j) u) := fun u => adaptedMap_apply Y p u
  simp only [stdPhi, ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.neg_apply, elemForm_apply3, hΞ, E7.coord_ofFun]
  simp only [phiNCoord, det3, signN, permN]
  simp
  ring

/-- `|η|_{φ_N} = ‖(Ξ_p⁻¹)^*η‖` (frame independence, `G2Frame.formNorm_eq`). -/
theorem formNorm_phiN {k : ℕ} (p : E3 × Y.ah.Y) (η : Alt k) :
    formNorm (phiN Y p) η =
      ‖pullAlt (((adaptedMap Y p).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) η‖ := by
  rw [phiN_eq_pullAlt_adaptedMap Y p, formNorm_eq]

/-- `Θ(φ_N) = Ξ_p^*ψ₀` (frame independence, `G2Frame.Theta_eq_pullAlt`). -/
theorem Theta_phiN (p : E3 × Y.ah.Y) :
    Theta (phiN Y p) = pullAlt (adaptedMap Y p : E7 →L[ℝ] E7) stdPsi := by
  rw [phiN_eq_pullAlt_adaptedMap Y p, Theta_eq_pullAlt]

/-- **Lemma (frame independence).** All frame-defined operators at `φ_N` are the standard
ones transported by `Ξ_p`: for `L ∈ {π₁, π₇, 𝖲, 𝖳}` and the inner products.
Proof: `frame (phiN Y p) = g ∘ Ξ_p` with `g` in the stabiliser of `φ₀` (`frame_spec`,
`pullAlt_phi0_trans_symm`); `g` is an isometry (`norm_apply_of_pullAlt_phi0`) fixing `ψ₀`
(`pullAlt_psi0_of_pullAlt_phi0`); `π₁` commutes with `g` (`pi1_pullAlt`), `π₇` too
(`pullAlt_iotaPsi`, `altInner3_pullAlt_of_isometry`, reindex the sum over an orthonormal basis), hence
`𝖲`, `𝖳`; `altInner3`, `altInner2` are `O(7)`-invariant. -/
theorem transport_phiN (p : E3 × Y.ah.Y) (η ζ : Alt 3) :
    transport3 (phiN Y p) pi1 η = pullAlt (adaptedMap Y p : E7 →L[ℝ] E7)
        (pi1 (pullAlt (((adaptedMap Y p).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) η)) ∧
    transport3 (phiN Y p) pi7 η = pullAlt (adaptedMap Y p : E7 →L[ℝ] E7)
        (pi7 (pullAlt (((adaptedMap Y p).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) η)) ∧
    opSφ (phiN Y p) η = pullAlt (adaptedMap Y p : E7 →L[ℝ] E7)
        (opS (pullAlt (((adaptedMap Y p).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) η)) ∧
    opTφ (phiN Y p) η = pullAlt (adaptedMap Y p : E7 →L[ℝ] E7)
        (opT (pullAlt (((adaptedMap Y p).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) η)) ∧
    inner3φ (phiN Y p) η ζ =
      altInner3 (pullAlt (((adaptedMap Y p).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) η)
        (pullAlt (((adaptedMap Y p).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) ζ) := by
  rw [phiN_eq_pullAlt_adaptedMap Y p]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact cfa_tr_eq pi1 (fun U hU x => cfa_pi1_stab U hU x) (adaptedMap Y p) η
  · exact cfa_tr_eq pi7 (fun U hU x => cfa_pi7_stab U hU x) (adaptedMap Y p) η
  · exact cfa_tr_eq opS (fun U hU x => cfa_opS_stab U hU x) (adaptedMap Y p) η
  · exact cfa_tr_eq opT (fun U hU x => cfa_opT_stab U hU x) (adaptedMap Y p) η
  · exact cfa_in_eq altInner3 (fun U hU x y =>
      altInner3_pullAlt_of_isometry U (norm_apply_of_pullAlt_phi0 U hU) x y) (adaptedMap Y p) η ζ

/-- **Lemma (frame independence of `∗`).** `∗_{φ_N}` is the standard star transported by
`Ξ_p`. Proof: as `transport_phiN`; the stabiliser element `g` has `det g = 1`
(`G2Frame.det_eq_one`), so it preserves `o7` and commutes with `o7.formHodgeStar`
(`Orientation.formHodgeStar` naturality under orientation-preserving isometries, Tau Ceti
`InnerProductSpace/HodgeStar`). -/
theorem starφ_phiN (p : E3 × Y.ah.Y) {k l : ℕ} (hkl : k + l = Module.finrank ℝ E7) (β : Alt k) :
    starφ (phiN Y p) hkl β = pullAlt (adaptedMap Y p : E7 →L[ℝ] E7)
      (G2.o7.formHodgeStar hkl
        (pullAlt (((adaptedMap Y p).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) β)) := by
  rw [phiN_eq_pullAlt_adaptedMap Y p]
  exact cfa_tr_eq (G2.o7.formHodgeStar hkl) (fun U hU x => cfa_star0_stab U hU hkl x)
    (adaptedMap Y p) β

end CoreFrame
end Existence
end EinsteinSmallDiameter
