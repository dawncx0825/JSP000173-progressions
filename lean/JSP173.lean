import JSP173.Structure
import JSP173.Packing
import JSP173.Logarithm

open Finset Filter Topology Real Asymptotics
namespace JSP173
open Removal

lemma subquadratic_bound (q : ℕ) (hq : 0 < q) :
    ∀ᶠ N : ℕ in atTop, q * F N 4 ≤ 2 * N^2 := by
  filter_upwards [eventually_ge_atTop q,
    eventually_ge_atTop (4*q * cutoff (rate (doubling q)))] with N hn hlarge
  obtain ⟨A,hA,_,hf,he⟩ := maximum_attained N 4 (by decide)
  have hn' : 0 < #A := hA.symm ▸ (hq.trans_le hn)
  have hsmall : q * #(triples A) < #A^2 := by
    by_contra! hd
    obtain ⟨B,hB,hs,hk⟩ := structured_subset hn' hd
    have hfree : Free 4 B := fun a d h ha => hf a d h (fun i hi => hB (ha i hi))
    have hpos : 0 < doubling q := by unfold doubling; positivity
    have h := Nat.mul_lt_mul_of_pos_left (bounded hpos hfree hk) (show 0 < 4*q by positivity)
    omega
  rw [he,mul_add,mul_one]
  rw [hA] at hsmall
  have : N ≤ N^2 := by exact Nat.le_self_pow (by decide) _
  omega

/-- The threshold for forcing a four-term progression is subquadratic. -/
theorem little_o : (fun N : ℕ => (F N 4 : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ)^2) := by
  rw [isLittleO_iff]
  intro ε he
  obtain ⟨q,hq⟩ := exists_nat_gt (2/ε)
  have hp : (0:ℝ) < q := (show (0:ℝ) < 2/ε by positivity).trans hq
  filter_upwards [subquadratic_bound q (by exact_mod_cast hp)] with N hN
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc]
  have h : (q:ℝ) * F N 4 ≤ 2 * (N : ℝ)^2 := by exact_mod_cast hN
  exact h.trans (mul_le_mul_of_nonneg_right ((div_lt_iff₀ he).mp hq).le (sq_nonneg _))

/-- Both assertions of JSP-000173 (Erdős problem 179). -/
theorem erdos179 :
    (fun N : ℕ => (F N 4 : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ)^2) ∧
    ∀ k : ℕ, 3 < k → Tendsto (fun N : ℕ => log (F N k) / log N) atTop (𝓝 2) :=
  ⟨little_o, fun k hk => logarithmic_limit k hk⟩

end JSP173

#print axioms JSP173.threshold_iff
#print axioms JSP173.erdos179
