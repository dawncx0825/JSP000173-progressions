import JSP173.Lower
open Real Filter Topology
namespace JSP173

theorem log_bounds {N k : ℕ} (hN : 6 ≤ N) (hk : 4 ≤ k) :
    2 * log N - (2 * log 6 + log 3) - 12 * √(log N) ≤ log (F N k) ∧
    log (F N k) ≤ log 2 + 2 * log N := by
  let m := N / 3
  have hm : 0 < m := by unfold m; omega
  have hM : (0 : ℝ) < m := by positivity
  have hP := F_pos N k
  have hQ : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hR : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  constructor
  · have h : ((m : ℝ)*exp (-4 * √(log m)))^3 ≤ 3*m*(F N k : ℝ) := by
      calc
        _ ≤ (rothNumberNat m : ℝ)^3 := pow_le_pow_left₀ (by positivity) Behrend.roth_lower_bound _
        _ ≤ _ := by exact_mod_cast cubic_lower hk hm (show 3*m ≤ N by unfold m; omega)
    have he := log_le_log (by positivity) h
    rw [log_pow, log_mul (by positivity) (by positivity), log_exp,
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at he
    have h₁ := log_le_log hQ (show (N : ℝ) ≤ 6*m by
      exact_mod_cast (show N ≤ 6*m by unfold m; omega))
    rw [log_mul (by positivity) (by positivity)] at h₁
    have h₂ := sqrt_le_sqrt (log_le_log hM (show (m : ℝ) ≤ N by
      exact_mod_cast (show m ≤ N by unfold m; omega)))
    push_cast at he
    linarith
  · have h : (F N k : ℝ) ≤ 2 * (N : ℝ)^2 := by
      have hh : (F N k : ℝ) ≤ (N : ℝ)^2 + 1 := by exact_mod_cast F_upper N k hk
      nlinarith
    have he := log_le_log (by positivity) h
    rw [log_mul (by positivity) (by positivity),log_pow] at he
    simpa using he

/-- The exponent is two for every fixed k at least four. -/
theorem logarithmic_limit (k : ℕ) (hk : 4 ≤ k) :
    Tendsto (fun N : ℕ => log (F N k) / log N) atTop (𝓝 2) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  have lim : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 6,
    lim.eventually (eventually_ge_atTop ((36/ε)^2)),
    lim.eventually (eventually_gt_atTop (3 * (2 * log 6 + log 3)/ε)),
    lim.eventually (eventually_gt_atTop (log 2/ε))] with N hN hL ha hb
  have hp : 0 < log N := log_pos (by exact_mod_cast (show 1 < N by omega))
  have h₁ := (div_lt_iff₀ he).mp ha
  have h₂ := (div_lt_iff₀ he).mp hb
  have h₃ := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp
    (le_sqrt_of_sq_le hL)) (sqrt_nonneg (log N))
  rw [mul_right_comm _ ε, ← sq, sq_sqrt hp.le] at h₃
  have h := log_bounds hN hk
  rw [Real.dist_eq,abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hp]
    linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hp]
    linarith

end JSP173
