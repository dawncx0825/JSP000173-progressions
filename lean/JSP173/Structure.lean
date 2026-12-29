import JSP173.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting

open Finset
open scoped Pointwise
namespace JSP173
namespace Structure

def reps (S : Finset ℤ) (d : ℤ) := (S ×ˢ S).filter (fun p => p.1 - p.2 = d)

lemma popular_bound {S D : Finset ℤ} {n K : ℕ}
    (h : ∀ d ∈ D, n ≤ K * #(reps S d)) : #D * n ≤ K * #S^2 := by
  calc
    _ = ∑ _d ∈ D, n := by simp
    _ ≤ ∑ d ∈ D, K * #(reps S d) := sum_le_sum h
    _ = K * #((S ×ˢ S).filter (fun p => p.1 - p.2 ∈ D)) := by
      rw [← mul_sum, ← sum_card_fiberwise_eq_card_filter (S ×ˢ S) D (fun p => p.1 - p.2)]
      rfl
    _ ≤ K * #S^2 := by
      exact Nat.mul_le_mul_left K ((card_filter_le ..).trans_eq (by rw [card_product,sq]))

def hood (A S : Finset ℤ) (t : ℤ) := A.filter (fun x => x+t ∈ S)

def bad (W D : Finset ℤ) := (W ×ˢ W).filter (fun p => p.1-p.2 ∉ D)

lemma degree (A S : Finset ℤ) (hS : ∀ y ∈ A, y+y ∈ S) :
    #(triples A) ≤ ∑ t ∈ A, #(hood A S t) := by
  have hmap : Set.MapsTo Prod.snd (triples A : Set (ℤ × ℤ)) A :=
    fun ⟨_,_⟩ hp => (mem_triples.mp hp).1.2
  rw [card_eq_sum_card_fiberwise hmap]
  apply sum_le_sum
  intro t _
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨x,z⟩ hp
    obtain ⟨hp,hz⟩ := mem_filter.mp hp
    obtain ⟨⟨hx,_⟩,_,y,hy,he⟩ := mem_triples.mp hp
    change z = t at hz
    subst z
    exact mem_filter.mpr ⟨hx, he.symm ▸ hS y hy⟩
  rintro ⟨x,z⟩ hp ⟨x',z'⟩ hp' he
  exact Prod.ext he ((mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm)

lemma sum_bad {A S : Finset ℤ} (K : ℕ)
    (D : Finset ℤ) (hD : ∀ d ∈ A-A, #A ≤ K * #(reps S d) → d ∈ D) :
    K * ∑ t ∈ A, #(bad (hood A S t) D) ≤ #A^3 := by
  let r := fun (t : ℤ) (p : ℤ × ℤ) => p.1+t ∈ S ∧ p.2+t ∈ S
  have he : ∀ t, bad (hood A S t) D = bipartiteAbove r (bad A D) t := by
    intro t
    ext ⟨x,y⟩
    simp [bad,hood,bipartiteAbove,r]
    tauto
  simp_rw [he]
  rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow, mul_sum]
  calc
    _ ≤ ∑ _p ∈ bad A D, #A := by
      apply sum_le_sum
      rintro ⟨x,y⟩ hp
      obtain ⟨⟨hx,hy⟩,hd⟩ : (x ∈ A ∧ y ∈ A) ∧ x-y ∉ D := by simpa [bad] using hp
      have hsmall := lt_of_not_ge (fun h => hd (hD _ (sub_mem_sub hx hy) h))
      refine le_trans (Nat.mul_le_mul_left _ ?_) hsmall.le
      apply card_le_card_of_injOn (fun t => (x+t,y+t))
      · intro t ht
        have ht' : x+t ∈ S ∧ y+t ∈ S := (mem_filter.mp ht).2
        exact mem_filter.mpr ⟨mem_product.mpr ht',by dsimp; omega⟩
      intro t _ u _ e
      exact add_left_cancel (congrArg Prod.fst e : x+t=x+u)
    _ ≤ #A^3 := by
      rw [sum_const,nsmul_eq_mul]
      exact (Nat.mul_le_mul_right _ (card_filter_le ..)).trans_eq (by rw [card_product]; ring)

lemma witness {A S D : Finset ℤ} {q : ℕ} (hn : 0 < #A)
    (hd : #A^2 ≤ q * ∑ t ∈ A, #(hood A S t))
    (hb : 64*q^2 * ∑ t ∈ A, #(bad (hood A S t) D) ≤ #A^3) :
    ∃ W ⊆ A, #A ≤ 2*q * #W ∧ 8 * #(bad W D) < #W^2 := by
  have h : ∃ t ∈ A, #A^2 + 32*q^2 * #(bad (hood A S t) D) < 2*q*#A * #(hood A S t) := by
    by_contra! h
    have hs := sum_le_sum h
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_const,nsmul_eq_mul] at hs
    have h1 := Nat.mul_le_mul_left #A hd
    have h2 : 0 < #A^3 := by positivity
    linarith
  obtain ⟨t,_,ht⟩ := h
  let W := hood A S t
  have hw : #A ≤ 2*q * #W := by
    apply le_of_mul_le_mul_left _ hn
    unfold W
    linarith [Nat.zero_le (32*q^2 * #(bad (hood A S t) D))]
  refine ⟨W,filter_subset ..,hw,?_⟩
  have hle := Nat.mul_le_mul_right (2*q*#W) hw
  by_contra! h'
  have hh := Nat.mul_le_mul_left (4*q^2) h'
  unfold W at hh hle
  linarith [Nat.zero_le (#A^2)]

def misses (W D : Finset ℤ) (x : ℤ) := W.filter fun z => x-z ∉ D

lemma prune {W D : Finset ℤ} (hb : 8 * #(bad W D) < #W^2) :
    ∃ B ⊆ W, #W ≤ 2 * #B ∧ ∀ d ∈ B-B, #W ≤ 2 * #(reps D d) := by
  let P := fun x => 4 * #(misses W D x) ≤ #W
  let B := W.filter P
  let C := W.filter (fun x => ¬ P x)
  have hc : #B + #C = #W := card_filter_add_card_filter_not P
  have hs : ∑ x ∈ W, #(misses W D x) = #(bad W D) := by
    simp only [bad,misses,card_filter,sum_product]
  have hC : #C * #W ≤ 4 * #(bad W D) := by
    calc
      _ = ∑ _x ∈ C, #W := by simp
      _ ≤ ∑ x ∈ C, 4 * #(misses W D x) := by
        apply sum_le_sum
        intro x hx
        exact le_of_not_ge (mem_filter.mp hx).2
      _ ≤ ∑ x ∈ W, 4 * #(misses W D x) :=
        sum_le_sum_of_subset (filter_subset ..)
      _ = _ := by rw [← mul_sum,hs]
  have hW : 0 < #W := Nat.pos_of_ne_zero (by intro e; rw [e] at hb; simp at hb)
  refine ⟨B,filter_subset ..,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hW
    linarith [congrArg (· * #W) hc]
  intro d hd
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hd
  have mx : 4 * #(misses W D x) ≤ #W := (mem_filter.mp hx).2
  have my : 4 * #(misses W D y) ≤ #W := (mem_filter.mp hy).2
  let Z := W \ (misses W D x ∪ misses W D y)
  have hZ : #W ≤ 2 * #Z := by
    have := card_union_le (misses W D x) (misses W D y)
    unfold Z
    rw [card_sdiff_of_subset (show misses W D x ∪ misses W D y ⊆ W from union_subset (filter_subset ..) (filter_subset ..))]
    omega
  refine hZ.trans (Nat.mul_le_mul_left _ ?_)
  apply card_le_card_of_injOn (fun z => (x-z,y-z))
  · intro z hz
    obtain ⟨hz,hm⟩ := mem_sdiff.mp hz
    simp [misses,hz] at hm
    exact mem_filter.mpr ⟨mem_product.mpr hm, by dsimp; omega⟩
  intro z _ t _ e
  exact sub_right_inj.mp (congrArg Prod.fst e : x-z=x-t)

end Structure
open Structure

def doubling (q : ℕ) := 16 * q^2 * (64*q^2)^2

/-- Many three-progressions give a large subset with small difference set. -/
theorem structured_subset {A : Finset ℤ} {q : ℕ} (hn : 0 < #A)
    (hd : #A^2 ≤ q * #(triples A)) :
    ∃ B ⊆ A, #A ≤ 4*q*#B ∧ #(B-B) ≤ doubling q * #B := by
  let S := A.image (fun y => y+y)
  let K := 64*q^2
  let D := (A-A).filter (fun d => #A ≤ K * #(reps S d))
  have hs : #S ≤ #A := card_image_le
  have hD : #D ≤ K * #A := by
    apply le_of_mul_le_mul_right _ hn
    have h := popular_bound (S := S) (D := D) (n := #A) (K := K)
      (fun _ h => (mem_filter.mp h).2)
    exact h.trans (by rw [mul_assoc K (#A),← sq];gcongr)
  have he := hd.trans (Nat.mul_le_mul_left q (degree A S (fun y hy => mem_image_of_mem _ hy)))
  have hbad := sum_bad (S := S) K D (fun _ h1 h2 => mem_filter.mpr ⟨h1,h2⟩)
  obtain ⟨W,hW,hw,hb⟩ := witness hn he hbad
  obtain ⟨B,hB,hbig,hpop⟩ := prune hb
  have hsize : #A ≤ 4*q*#B := by linarith [Nat.mul_le_mul_left q hbig]
  refine ⟨B,hB.trans hW,hsize,?_⟩
  have hp : ∀ d ∈ B-B, #A ≤ 4*q * #(reps D d) := by
    intro d hd'
    linarith [Nat.mul_le_mul_left q (hpop d hd')]
  apply le_of_mul_le_mul_right _ hn
  calc
    _ ≤ 4*q * #D^2 := popular_bound hp
    _ ≤ 4*q * (K * #A)^2 := by gcongr
    _ = 4*q*K^2 * #A * #A := by ring
    _ ≤ 4*q*K^2 * (4*q*#B) * #A := by gcongr
    _ = doubling q * #B * #A := by unfold doubling K; ring

end JSP173
