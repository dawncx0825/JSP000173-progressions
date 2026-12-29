import JSP173.Basic

open Finset Filter Topology Real
namespace JSP173

lemma fat_fiber {α β : Type*} [DecidableEq β] {U : Finset α} {V : Finset β}
    (hne : V.Nonempty) (f : α → β) (hf : Set.MapsTo f U V) :
    ∃ t ∈ V, #U ≤ #V * #{x ∈ U | f x = t} := by
  obtain ⟨t,ht,hmax⟩ := V.exists_max_image (fun i => #{x ∈ U | f x = i}) hne
  refine ⟨t, ht, ?_⟩
  rw [card_eq_sum_card_fiberwise hf]
  exact (sum_le_sum hmax).trans_eq (by simp)

private def point (m t : ℕ) (i : ℤ) (x : ℕ) : ℤ :=
  1 + 10 * (m : ℤ) * i + (if i = 1 then (t : ℤ) - m + x else 2 * (x : ℤ))

private def layers (B : Finset ℕ) (m t : ℕ) :=
  (B.image (point m t 0) ∪ B.image (point m t 1)) ∪ B.image (point m t 2)

private lemma unpack {B : Finset ℕ} {m t : ℕ} (hB : B ⊆ range m) (ht : t < 3*m)
    {p : ℤ} (hp : p ∈ layers B m t) :
    ∃ i : ℤ, 0 ≤ i ∧ i ≤ 2 ∧ (∃ x ∈ B, p = point m t i x) ∧
      1 + 10 * (m : ℤ) * i - m ≤ p ∧ p ≤ 1 + 10 * (m : ℤ) * i + 3*m := by
  have hh : ∃ i : ℤ, 0 ≤ i ∧ i ≤ 2 ∧ ∃ x ∈ B, p = point m t i x := by
    simp only [layers, mem_union,mem_image] at hp
    rcases hp with ((⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩) | ⟨x,hx,rfl⟩)
    · exact ⟨0, by decide, by decide, x,hx,rfl⟩
    · exact ⟨1, by decide, by decide, x,hx,rfl⟩
    · exact ⟨2, by decide, by decide, x,hx,rfl⟩
  obtain ⟨i,hi,hii,x,hx,rfl⟩ := hh
  refine ⟨i,hi,hii,⟨x,hx,rfl⟩,?_⟩
  have := mem_range.mp (hB hx)
  unfold point
  split <;> omega

private lemma tag_eq {m i j k a b c : ℤ} (hm : 0 < m) (h : a+c=b+b)
    (ha : 1+10*m*i-m ≤ a ∧ a ≤ 1+10*m*i+3*m)
    (hb : 1+10*m*j-m ≤ b ∧ b ≤ 1+10*m*j+3*m)
    (hc : 1+10*m*k-m ≤ c ∧ c ≤ 1+10*m*k+3*m) : i+k=j+j := by
  by_contra ne
  rcases lt_or_gt_of_ne ne with h'|h'
  · have := mul_le_mul_of_nonneg_left (show i+k+1 ≤ j+j by omega) hm.le
    linarith
  · have := mul_le_mul_of_nonneg_left (show j+j+1 ≤ i+k by omega) hm.le
    linarith

private lemma good_layers {B : Finset ℕ} {m t : ℕ} (hm : 0 < m)
    (hB : B ⊆ range m) (ht : t < 3*m) (h : ThreeAPFree (B : Set ℕ)) :
    Pos (layers B m t) ∧ Free 4 (layers B m t) := by
  constructor
  · intro p hp
    obtain ⟨i,hi,hii,⟨x,_,rfl⟩,_⟩ := unpack hB ht hp
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl|rfl|rfl <;> norm_num [point] <;> omega
  rw [Free.four]
  intro a d hd h0 h1 h2 h3
  obtain ⟨i,hi,hii,⟨x,hx,ex⟩,bi⟩ := unpack hB ht h0
  obtain ⟨j,hj,hjj,⟨y,hy,ey⟩,bj⟩ := unpack hB ht h1
  obtain ⟨k,hk,hkk,⟨z,hz,ez⟩,bk⟩ := unpack hB ht h2
  obtain ⟨l,hl,hll,_,bl⟩ := unpack hB ht h3
  have hm' : 0 < (m : ℤ) := by omega
  have e := tag_eq hm' (by omega) bi bj bk
  have e' := tag_eq hm' (by omega) bj bk bl
  have ij : j = i := by omega
  have ik : k = i := by omega
  subst j k
  have hxyz : x+z=y+y := by
    by_cases hi' : i = 1 <;> simp only [point,hi',ite_true,ite_false] at ex ey ez <;> omega
  have : x = y := h hx hy hz hxyz
  subst x
  omega

private def shift (m : ℕ) (p : ℕ × ℕ × ℕ) := p.1 + p.2.2 + m - p.2.1

/-- Count triples of points from a Behrend set by a common translation of the middle layer. -/
theorem cubic_lower {N k m : ℕ} (hk : 4 ≤ k) (hm : 0 < m) (hN : 3*m ≤ N) :
    rothNumberNat m ^ 3 ≤ 3*m * F N k := by
  obtain ⟨B,hB,hcard,hf⟩ := rothNumberNat_spec m
  have small : ∀ x ∈ B, x < m := fun _ hx => mem_range.mp (hB hx)
  let U := B ×ˢ B ×ˢ B
  have hmap : Set.MapsTo (shift m) U (range (3*m)) := by
    rintro ⟨x,y,z⟩ hp
    obtain ⟨hx,hy,hz⟩ : x ∈ B ∧ y ∈ B ∧ z ∈ B := by simpa [U] using hp
    have := small x hx
    have := small z hz
    apply mem_range.mpr
    dsimp [shift]
    omega
  obtain ⟨t,ht,hle⟩ := fat_fiber (nonempty_range_iff.mpr (by omega)) _ hmap
  let L := layers B m t
  have hv := good_layers hm hB (mem_range.mp ht) hf
  have hc : #L ≤ N := by
    have hbb := card_le_card hB
    rw [card_range] at hbb
    unfold L layers
    exact (card_union_le ..).trans ((Nat.add_le_add
      ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le))
      card_image_le).trans (by omega))
  have inj : #{p ∈ U | shift m p = t} ≤ #(triples L) := by
    apply card_le_card_of_injOn (fun p => (point m t 0 p.1, point m t 2 p.2.2))
    · rintro ⟨x,y,z⟩ hp
      obtain ⟨⟨hx,hy,hz⟩,he⟩ : (x ∈ B ∧ y ∈ B ∧ z ∈ B) ∧ x+z+m-y = t := by
        simpa [U,shift] using mem_filter.mp hp
      have hh := small x hx
      have hh' := small y hy
      apply mem_triples.mpr
      unfold L layers
      refine ⟨⟨mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hx)),
        mem_union_right _ (mem_image_of_mem _ hz)⟩,?_,point m t 1 y,
        mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hy)),?_⟩ <;>
        norm_num [point] <;> omega
    rintro ⟨x,y,z⟩ hp ⟨x',y',z'⟩ hp' he
    have e1 := mem_filter.mp hp
    have e2 := mem_filter.mp hp'
    simp [U,shift] at e1 e2
    have := small y e1.1.2.1
    have := small y' e2.1.2.1
    simp [point] at he ⊢
    omega
  simp only [U,card_product,hcard,card_range] at hle
  rw [show rothNumberNat m ^ 3 = rothNumberNat m * (rothNumberNat m * rothNumberNat m) by ring]
  exact hle.trans (Nat.mul_le_mul_left _ (inj.trans (lower_of_set hk hc hv.1 hv.2).le))

end JSP173
