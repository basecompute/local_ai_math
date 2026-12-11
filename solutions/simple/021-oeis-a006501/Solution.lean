import OMAStatements.S_oeis_a006501

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a006501.main := by
  intro n
  -- 1 - X^3 factors as (1 - X)(1 + X + X^2), hence the two denominators agree.
  have hden : ((1 - X)^2 * (1 - X^3)^2 : PowerSeries ℚ) = (1 - X)^4 * (1 + X + X^2)^2 := by
    ring
  have h : OMA.S_oeis_a006501.seriesA = (1 + X^2) * OMA.S_oeis_a006501.seriesB := by
    unfold OMA.S_oeis_a006501.seriesA OMA.S_oeis_a006501.seriesB
    rw [hden]
  rw [h, add_mul, one_mul, map_add, coeff_X_pow_mul' _ 2 n]
