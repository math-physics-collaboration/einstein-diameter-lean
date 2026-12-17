import EinsteinSmallDiameter.Existence.CoreStep3Aux2
import EinsteinSmallDiameter.Existence.CoreStep2Aux3
import EinsteinSmallDiameter.Existence.CoreStep1AuxB1
import EinsteinSmallDiameter.Existence.CoreKernelAux

open scoped ContDiff Manifold Topology InnerProductSpace
open Set Bundle Module
set_option linter.unusedSectionVars false

namespace EinsteinSmallDiameter
namespace Existence
namespace CoreStep3Aux
open Construction CoreProduct CoreFrame G2 CoreStep1AuxB CoreKernelAux
local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)
variable (Y : CoreY)

theorem symm_e (pt : E3 × Y.ah.Y) (i : Fin 7) :
    (adaptedMap Y pt).symm (E7.e i) = sgT i • Ef Y pt (pmT i) := by
  apply symm_eq_of
  rw [map_smul]
  fin_cases i <;> simp [sgT, pmT, Ef, Xi_X0, Xi_X1, Xi_X2, Xi_F0, Xi_F1, Xi_F2, Xi_F3]

/-- components of the form on the adapted frame -/
noncomputable def Dfun (pt : E3 × Y.ah.Y) (ζ : Alt 3) (p q r : Fin 7) : ℝ :=
  ζ ![Ef Y pt p, Ef Y pt q, Ef Y pt r]

theorem smul3 (ζ : Alt 3) (a b c : ℝ) (x y z : E7) :
    ζ ![a • x, b • y, c • z] = a * b * c * ζ ![x, y, z] := by
  have := ζ.toMultilinearMap.map_smul_univ (![a, b, c]) (![x, y, z])
  have e : (fun i => (![a, b, c] i) • (![x, y, z] i)) = ![a • x, b • y, c • z] := by
    funext i; fin_cases i <;> rfl
  rw [e] at this
  simp only [Fin.prod_univ_three] at this
  have h2 : ζ ![a • x, b • y, c • z] = (a * b * c) • ζ ![x, y, z] := by
    simpa using this
  rw [h2]; simp

theorem eta_e (pt : E3 × Y.ah.Y) (ζ : Alt 3) (i j k : Fin 7) :
    pullAlt (((adaptedMap Y pt).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) ζ ![E7.e i, E7.e j, E7.e k] =
      Eco (Dfun Y pt ζ) i j k := by
  rw [pullAlt_apply]
  have : (fun a => (((adaptedMap Y pt).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (![E7.e i, E7.e j, E7.e k] a)) =
      ![sgT i • Ef Y pt (pmT i), sgT j • Ef Y pt (pmT j), sgT k • Ef Y pt (pmT k)] := by
    funext a; fin_cases a <;> simp [symm_e]
  rw [this, smul3]
  rfl


theorem asd_rel {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [_i : Fact (finrank ℝ V = 4)] (o : Orientation ℝ V (Fin 4))
    (F : OrthonormalBasis (Fin 4) ℝ V) (hs' : o.volumeForm ⇑F = -1) (hkl : 2 + 2 = finrank ℝ V)
    (β : V [⋀^Fin 2]→L[ℝ] ℝ) (h : o.formHodgeStar hkl β = -β) :
    β ![F 0, F 1] = β ![F 2, F 3] ∧ β ![F 0, F 2] = - β ![F 1, F 3] ∧
      β ![F 0, F 3] = β ![F 1, F 2] := by
  have k01 := CoreStep2Aux.star_pair o F hs' hkl β 0 1
  have k02 := CoreStep2Aux.star_pair o F hs' hkl β 0 2
  have k03 := CoreStep2Aux.star_pair o F hs' hkl β 0 3
  rw [h, CoreStep2Aux.sE01 o F hs' hkl, map_neg, AsdAux.inner_E2] at k01
  rw [h, CoreStep2Aux.sE02 o F hs' hkl, AsdAux.inner_E2] at k02
  rw [h, CoreStep2Aux.sE03 o F hs' hkl, map_neg, AsdAux.inner_E2] at k03
  simp only [ContinuousAlternatingMap.neg_apply] at k01 k02 k03
  refine ⟨by linarith, by linarith, by linarith⟩

theorem pi_zero (η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3) (pt : (E3 × Y.ah.Y))
    (hA : atPoint η pt ![Xv 0, Xv 1, Xv 2] = 0)
    (hB : ∀ i j, sliceY Y (contractX Y j (contractX Y i η)) pt.1 pt.2 = 0)
    (hC : sliceY Y η pt.1 pt.2 = 0)
    (hasd : ∀ i, TauCeti.RoughForm.hodgeStar Y.ah.orientation (show 2 + 2 = 4 by norm_num)
        (sliceY Y (contractX Y i η) pt.1) pt.2 = -sliceY Y (contractX Y i η) pt.1 pt.2) :
    transport3 (phiN Y pt) pi1 (η pt) = 0 ∧ transport3 (phiN Y pt) pi7 (η pt) = 0 := by
  set ζ : Alt 3 := atPoint η pt with hζ
  have hB' : ∀ i j (v : E4), ζ ![Xv i, Xv j, incYL v] = 0 := fun i j v => by
    have h1 := congrArg (fun f : E4 [⋀^Fin 1]→L[ℝ] ℝ => f ![v]) (hB i j)
    exact (cur1_apply ζ (Xv i) (Xv j) v).symm.trans h1
  have hC' : ∀ u v z : E4, ζ ![incYL u, incYL v, incYL z] = 0 := fun u v z => by
    have h1 := congrArg (fun f : E4 [⋀^Fin 3]→L[ℝ] ℝ => f ![u, v, z]) hC
    exact (comp3_apply ζ u v z).symm.trans h1
  have hν : ∀ i : Fin 3,
      ζ ![Xv i, incYL (Fv Y pt.2 0), incYL (Fv Y pt.2 1)] =
        ζ ![Xv i, incYL (Fv Y pt.2 2), incYL (Fv Y pt.2 3)] ∧
      ζ ![Xv i, incYL (Fv Y pt.2 0), incYL (Fv Y pt.2 2)] =
        - ζ ![Xv i, incYL (Fv Y pt.2 1), incYL (Fv Y pt.2 3)] ∧
      ζ ![Xv i, incYL (Fv Y pt.2 0), incYL (Fv Y pt.2 3)] =
        ζ ![Xv i, incYL (Fv Y pt.2 1), incYL (Fv Y pt.2 2)] := fun i => by
    letI := Y.ah.orientation.fact_finrank_tangentSpace pt.2
    have hs := CoreStep2Aux.vol_adapted Y pt.2
    have h := hasd i
    rw [TauCeti.RoughForm.hodgeStar_apply] at h
    have key := asd_rel (Y.ah.orientation.orientationAt pt.2) (adaptedBasis Y pt.2) hs
      (Y.ah.orientation.fact_finrank_tangentSpace pt.2).out.symm
      (sliceY Y (contractX Y i η) pt.1 pt.2) h
    have c2 : ∀ u v : E4, sliceY Y (contractX Y i η) pt.1 pt.2 ![u, v] = ζ ![Xv i, incYL u, incYL v] :=
      fun u v => cur2_apply ζ (Xv i) u v
    obtain ⟨k1, k2, k3⟩ := key
    have c2' : ∀ a b : Fin 4, sliceY Y (contractX Y i η) pt.1 pt.2
        ![adaptedBasis Y pt.2 a, adaptedBasis Y pt.2 b] =
        ζ ![Xv i, incYL (Fv Y pt.2 a), incYL (Fv Y pt.2 b)] := fun a b => c2 _ _
    rw [c2' 0 1, c2' 2 3] at k1
    rw [c2' 0 2, c2' 1 3] at k2
    rw [c2' 0 3, c2' 1 2] at k3
    exact ⟨k1, k2, k3⟩
  have hs1 : ∀ p q r, Dfun Y pt ζ p q r = - Dfun Y pt ζ q p r := fun p q r =>
    swap01_kernelAux ζ _ _ _
  have hs2 : ∀ p q r, Dfun Y pt ζ p q r = - Dfun Y pt ζ p r q := fun p q r =>
    swap12_kernelAux ζ _ _ _
  have hz : ∀ a b c : Fin 7, a < b → b < c → ¬ (a.val < 3 ∧ 3 ≤ b.val) →
      Dfun Y pt ζ a b c = 0 := by
    intro a b c hab hbc hn
    unfold Dfun
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at hab hbc hn ⊢ <;>
      first
      | exact hA
      | exact hB' _ _ _
      | exact hC' _ _ _
  have hr : ∀ i : Fin 7, i.val < 3 →
      Dfun Y pt ζ i 3 4 = Dfun Y pt ζ i 5 6 ∧ Dfun Y pt ζ i 3 5 = - Dfun Y pt ζ i 4 6 ∧
        Dfun Y pt ζ i 3 6 = Dfun Y pt ζ i 4 5 := by
    intro i hi
    unfold Dfun
    fin_cases i <;> simp at hi ⊢
    · exact hν 0
    · exact hν 1
    · exact hν 2
  have core := core_algebra (Dfun Y pt ζ) hs1 hs2 hz hr
  have z1 : pi1 (pullAlt (((adaptedMap Y pt).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) ζ) = 0 := by
    have : altInner3 (pullAlt (((adaptedMap Y pt).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) ζ) phi0 = 0 := by
      rw [inner_phi0_expand]
      simp only [eta_e]
      exact core.1
    unfold pi1; rw [this]; simp
  have z7 : pi7 (pullAlt (((adaptedMap Y pt).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) ζ) = 0 := by
    unfold pi7
    simp only [Fin.sum_univ_seven, inner_iota0_expand, inner_iota1_expand, inner_iota2_expand,
      inner_iota3_expand, inner_iota4_expand, inner_iota5_expand, inner_iota6_expand, eta_e]
    obtain ⟨_, c0, c1, c2, c3, c4, c5, c6⟩ := core
    rw [c0, c1, c2, c3, c4, c5, c6]
    simp
  have tp := transport_phiN Y pt (η pt) (η pt)
  have e0 : ∀ {k : ℕ}, pullAlt (adaptedMap Y pt : E7 →L[ℝ] E7) (0 : Alt k) = 0 := by
    intro k; ext v; simp [pullAlt]
  refine ⟨?_, ?_⟩
  · rw [tp.1]; exact (congrArg _ z1).trans e0
  · rw [tp.2.1]; exact (congrArg _ z7).trans e0

end CoreStep3Aux
end Existence
end EinsteinSmallDiameter
