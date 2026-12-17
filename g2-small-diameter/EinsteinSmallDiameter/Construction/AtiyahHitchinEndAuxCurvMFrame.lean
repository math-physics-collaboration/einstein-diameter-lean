import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxCurvMClosed

namespace EinsteinSmallDiameter.Construction.AHEndAux

/-- Cauchy-Schwarz with weights over a triple index. -/
theorem cs_triple (c m R : Fin 4 → Fin 4 → Fin 4 → ℝ) (hc : ∀ i j k, 0 < c i j k) :
    (∑ i, ∑ j, ∑ k, R i j k * m i j k) ^ 2 ≤
      (∑ i, ∑ j, ∑ k, R i j k ^ 2 / c i j k) * (∑ i, ∑ j, ∑ k, c i j k * m i j k ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4 × Fin 4 × Fin 4))
    (fun t => R t.1 t.2.1 t.2.2 / Real.sqrt (c t.1 t.2.1 t.2.2))
    (fun t => Real.sqrt (c t.1 t.2.1 t.2.2) * m t.1 t.2.1 t.2.2)
  simp only [Fintype.sum_prod_type] at h
  have e1 : ∀ i j k, R i j k / Real.sqrt (c i j k) * (Real.sqrt (c i j k) * m i j k) = R i j k * m i j k := by
    intro i j k
    have : Real.sqrt (c i j k) ≠ 0 := (Real.sqrt_pos.2 (hc i j k)).ne'
    field_simp
  have e2 : ∀ i j k, (R i j k / Real.sqrt (c i j k)) ^ 2 = R i j k ^ 2 / c i j k := by
    intro i j k; rw [div_pow, Real.sq_sqrt (hc i j k).le]
  have e3 : ∀ i j k, (Real.sqrt (c i j k) * m i j k) ^ 2 = c i j k * m i j k ^ 2 := by
    intro i j k; rw [mul_pow, Real.sq_sqrt (hc i j k).le]
  simpa only [e1, e2, e3] using h

theorem prod_sums (a b d : Fin 4 → ℝ) :
    (∑ i, a i) * (∑ j, b j) * (∑ k, d k) = ∑ i, ∑ j, ∑ k, a i * b j * d k := by
  simp only [Fin.sum_univ_four]; ring

/-- Frame bound: `|R(x,y)w|²_G ≤ (∑ G_l R²/(G_iG_jG_k)) |x|²|y|²|w|²` for a diagonal metric `G`. -/
theorem frame_cs (G : Fin 4 → ℝ) (hG : ∀ a, 0 < G a) (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (x y w : Fin 4 → ℝ) :
    ∑ l, G l * (∑ i, ∑ j, ∑ k, R l k i j * x i * y j * w k) ^ 2 ≤
      (∑ l, ∑ k, ∑ i, ∑ j, G l * (R l k i j ^ 2 / (G i * G j * G k))) *
        ((∑ a, G a * x a ^ 2) * (∑ a, G a * y a ^ 2) * (∑ a, G a * w a ^ 2)) := by
  have hZ : (∑ a, G a * x a ^ 2) * (∑ a, G a * y a ^ 2) * (∑ a, G a * w a ^ 2) =
      ∑ i, ∑ j, ∑ k, (G i * G j * G k) * (x i * y j * w k) ^ 2 := by
    rw [prod_sums]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hZ, Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ => ?_
  have h := cs_triple (fun i j k => G i * G j * G k) (fun i j k => x i * y j * w k)
    (fun i j k => R l k i j) (fun i j k => by have := hG i; have := hG j; have := hG k; positivity)
  have e : ∀ i j k, R l k i j * x i * y j * w k = R l k i j * (x i * y j * w k) := fun i j k => by ring
  simp only [e]
  have hS : (∑ k, ∑ i, ∑ j, G l * (R l k i j ^ 2 / (G i * G j * G k))) =
      G l * ∑ i, ∑ j, ∑ k, R l k i j ^ 2 / (G i * G j * G k) := by
    simp only [Fin.sum_univ_four, mul_add]; ring
  rw [hS]
  calc G l * (∑ i, ∑ j, ∑ k, R l k i j * (x i * y j * w k)) ^ 2
      ≤ G l * ((∑ i, ∑ j, ∑ k, R l k i j ^ 2 / (G i * G j * G k)) *
          (∑ i, ∑ j, ∑ k, (G i * G j * G k) * (x i * y j * w k) ^ 2)) :=
        mul_le_mul_of_nonneg_left h (hG l).le
    _ = _ := by ring

end EinsteinSmallDiameter.Construction.AHEndAux
