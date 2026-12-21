import Target

namespace ErdosSzekeresProducts

open scoped BigOperators

/-- A weighted product on the unit interval is largest at the ratio of
its first exponent to the sum of its exponents. -/
theorem power_product_max {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    x ^ p * (1 - x) ^ q ≤
      ((p : ℝ) / (p + q)) ^ p * ((q : ℝ) / (p + q)) ^ q := by
  let total : ℝ := (p : ℝ) + q
  let u := (p : ℝ) / total
  let v := (q : ℝ) / total
  have totalPos : 0 < total := by dsimp [total]; positivity
  have upos : 0 < u := by dsimp [u]; positivity
  have vpos : 0 < v := by dsimp [v]; positivity
  have sums : u + v = 1 := by
    dsimp [u, v, total]
    field_simp
  have h₁ : 0 ≤ x / u := div_nonneg hx upos.le
  have h₂ : 0 ≤ (1 - x) / v := div_nonneg (sub_nonneg.mpr hx') vpos.le
  have bound := Real.geom_mean_le_arith_mean2_weighted upos.le vpos.le h₁ h₂ sums
  have arithmetic : u * (x / u) + v * ((1 - x) / v) = 1 := by
    field_simp
    ring
  rw [arithmetic] at bound
  have normalized := pow_le_pow_left₀ (show 0 ≤ (x / u) ^ u * ((1 - x) / v) ^ v by positivity)
    bound (p + q)
  have castTotal : ((p + q : ℕ) : ℝ) = total := by simp [total]
  have uTotal : u * total = p := div_mul_cancel₀ _ totalPos.ne'
  have vTotal : v * total = q := div_mul_cancel₀ _ totalPos.ne'
  rw [mul_pow, ← Real.rpow_mul_natCast h₁, ← Real.rpow_mul_natCast h₂,
    castTotal, uTotal, vTotal, Real.rpow_natCast, Real.rpow_natCast, one_pow] at normalized
  have fraction : (x / u)^p * ((1-x) / v)^q = (x^p * (1-x)^q) / (u^p * v^q) := by
    rw [div_pow x u p, div_pow (1-x) v q, div_mul_div_comm]
  rw [fraction] at normalized
  exact (div_le_one (show 0 < u ^ p * v ^ q by positivity)).mp normalized

end ErdosSzekeresProducts

#print axioms ErdosSzekeresProducts.power_product_max
