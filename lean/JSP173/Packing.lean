import JSP173.Removal
import JSP173.Lower

open Finset
open scoped Pointwise NNRat
namespace JSP173.Removal
variable {B : Finset ℤ}

def params (B : Finset ℤ) :=
  ((4 : ℕ) • B) ×ˢ ((6 : ℕ) • B - (1 : ℕ) • B)

lemma param_bound {K : ℕ} (hb : 0 < #B) (hk : #(B-B) ≤ K * #B) :
    #(params B) ≤ K^11 * #B^2 := by
  have hK : (#(B-B) / #B : ℚ≥0) ≤ K := by
    apply (div_le_iff₀ (by positivity : (0:ℚ≥0) < #B)).mpr
    exact_mod_cast hk
  have hB := card_pos.mp hb
  have h4 : #((4 : ℕ) • B) ≤ K^4 * #B := by
    have h : (#((4 : ℕ) • B) : ℚ≥0) ≤ (K : ℚ≥0)^4 * #B :=
      (pluennecke_ruzsa_inequality_nsmul_sub hB B 4).trans (by gcongr)
    exact_mod_cast h
  have h7 : #((6 : ℕ) • B - (1 : ℕ) • B) ≤ K^7 * #B := by
    have h : (#((6 : ℕ) • B - (1 : ℕ) • B) : ℚ≥0) ≤ (K : ℚ≥0)^(6+1 : ℕ) * #B :=
      (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hB B 6 1).trans (by gcongr)
    exact_mod_cast h
  rw [params,card_product]
  exact (Nat.mul_le_mul h4 h7).trans_eq (by ring)

def project (p : Tuple B × ↥B) : ℤ × ℤ := (total p.1, moment p.1 - p.2)

lemma project_mem (p : Tuple B × ↥B) : project p ∈ params B := by
  rcases p with ⟨x,t⟩
  have small (i : I) : (x i : ℤ) ∈ B := (x i).property
  have hh (i : I) : (x i : ℤ) + x i ∈ B+B := add_mem_add (small _) (small _)
  rw [params,project]
  apply mem_product.mpr
  constructor
  · change total x ∈ (4 : ℕ) • B
    rw [show (4 : ℕ) = 1+1+1+1 from rfl, add_nsmul,add_nsmul,add_nsmul,one_nsmul]
    exact add_mem_add (add_mem_add (add_mem_add (small 0) (small 1)) (small 2)) (small 3)
  · change moment x - t ∈ (6 : ℕ) • B - (1 : ℕ) • B
    rw [one_nsmul]
    apply sub_mem_sub _ t.property
    rw [show (6 : ℕ) = (1+(1+1))+((1+1)+1) from rfl, add_nsmul, add_nsmul, add_nsmul,
      one_nsmul]
    rw [show moment x = (x 1 : ℤ) + (x 2 + (x 2 : ℤ)) + (x 3 + ((x 3 : ℤ) + x 3)) by
      unfold moment; ring]
    exact add_mem_add (add_mem_add (small 1) (hh 2)) (add_mem_add (small 3) (hh 3))

lemma lower_full {K : ℕ} (hb : 0 < #B) (hk : #(B-B) ≤ K * #B) :
    ∃ u v, #B^5 ≤ K^11 * #B^2 * (full B u v).ncard := by
  let U := (univ : Finset (Tuple B × ↥B))
  have hn : (params B).Nonempty := by
    obtain ⟨x,hx⟩ := card_pos.mp hb
    exact ⟨_,project_mem ((fun _ => ⟨x,hx⟩),⟨x,hx⟩)⟩
  obtain ⟨⟨u,v⟩,_,h⟩ := fat_fiber (U := U) hn project (fun p _ => project_mem p)
  refine ⟨u,v,?_⟩
  have hu : #U = #B^5 := by
    simp only [U,card_univ,Fintype.card_prod,Tuple,Fintype.card_fun,Fintype.card_coe,
      I,Fintype.card_fin]
    ring
  rw [← hu]
  refine h.trans (Nat.mul_le_mul (param_bound hb hk) ?_)
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard_of_injOn Prod.fst
  · rintro ⟨x,t⟩ hx
    obtain ⟨hs,ht⟩ : total x = u ∧ moment x - t = v := Prod.mk.inj (mem_filter.mp hx).2
    intro e _ i _
    change form u v x i ∈ B
    rw [form,hs,sub_self,mul_zero,add_zero,← ht,sub_sub_cancel]
    exact t.property
  rintro ⟨x,t⟩ hx ⟨y,r⟩ hy he
  change x = y at he
  subst y
  have ht : moment x - t = v := (Prod.mk.inj (mem_filter.mp hx).2).2
  have hr : moment x - r = v := (Prod.mk.inj (mem_filter.mp hy).2).2
  exact Prod.ext rfl (Subtype.ext (sub_right_inj.mp (ht.trans hr.symm)))

noncomputable def rate (K : ℕ) : ℝ := 1 / (8 * (K : ℝ)^11)

theorem bounded {K : ℕ} (hK : 0 < K) (hf : Free 4 B) (hk : #(B-B) ≤ K * #B) :
    #B < cutoff (rate K) := by
  by_contra! hb
  have hrate : 0 < rate K := by unfold rate; positivity
  have hB : 0 < #B := lt_of_lt_of_le (show 0 < cutoff (rate K) from ack_pos _ _) hb
  obtain ⟨u,v,h⟩ := lower_full hB hk
  have hl : (#B : ℝ)^5 ≤ (K : ℝ)^11 * (#B : ℝ)^2 * (full B u v).ncard :=
    by exact_mod_cast h
  have hr := removal hrate hf hb u v
  have ha : (#B : ℝ)^6 ≤ (#B : ℝ)^6 / 2 := by
    calc
      _ = (#B : ℝ)^5 * #B := by ring
      _ ≤ ((K : ℝ)^11 * (#B : ℝ)^2 * (full B u v).ncard) * #B := by gcongr
      _ = (K : ℝ)^11 * (#B : ℝ)^2 * ((full B u v).ncard * (#B : ℝ)) := by ring
      _ ≤ (K : ℝ)^11 * (#B : ℝ)^2 * (4 * rate K * (#B : ℝ)^4) := by gcongr
      _ = _ := by unfold rate; field_simp; ring
  linarith [show (0:ℝ) < (#B : ℝ)^6 by positivity]

end JSP173.Removal
