import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Positive integer sets. Count each three-term progression by its increasing endpoints. -/
open Finset
namespace JSP173

def Free (k : ℕ) (A : Finset ℤ) : Prop :=
  ∀ a d : ℤ, 0 < d → (∀ i : ℕ, i < k → a + i * d ∈ A) → False

def triples (A : Finset ℤ) : Finset (ℤ × ℤ) :=
  (A ×ˢ A).filter fun p => p.1 < p.2 ∧ ∃ y ∈ A, p.1 + p.2 = y + y

lemma mem_triples {A : Finset ℤ} {x z : ℤ} :
    (x,z) ∈ triples A ↔ (x ∈ A ∧ z ∈ A) ∧ x < z ∧ ∃ y ∈ A, x + z = y + y := by
  simp [triples]

def Pos (A : Finset ℤ) := ∀ x ∈ A, 0 < x

def counts (N k : ℕ) : Set ℕ :=
  {m | ∃ A : Finset ℤ, #A = N ∧ Pos A ∧ Free k A ∧ #(triples A) = m}

/-- The least number of 3-progressions forcing a k-progression in any N-set. -/
noncomputable def F (N k : ℕ) : ℕ := sSup (counts N k) + 1

lemma count_bdd (N k : ℕ) : N ^ 2 ∈ upperBounds (counts N k) := by
  rintro _ ⟨A, rfl, _, _, rfl⟩
  simpa [sq, triples] using (card_filter_le (A ×ˢ A)
    (fun p => p.1 < p.2 ∧ ∃ y ∈ A, p.1 + p.2 = y + y))

lemma F_pos (N k : ℕ) : 0 < F N k := by unfold F; omega

lemma Free.mono {k l : ℕ} {A : Finset ℤ} (h : Free k A) (hkl : k ≤ l) : Free l A :=
  fun a d hd hp => h a d hd fun i hi => hp i (hi.trans_le hkl)

lemma Free.four {A : Finset ℤ} :
    Free 4 A ↔ ∀ a d : ℤ, 0 < d → a ∈ A → a+d ∈ A → a+2*d ∈ A → a+3*d ∈ A → False := by
  constructor
  · intro h a d hd h0 h1 h2 h3
    apply h a d hd
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> norm_num <;> assumption
  · intro h a d hd hp
    apply h a d hd
    · simpa using hp 0 (by decide)
    · simpa using hp 1 (by decide)
    · simpa using hp 2 (by decide)
    · simpa using hp 3 (by decide)

lemma pad {A : Finset ℤ} (hA : Pos A) (hf : Free 4 A) {N : ℕ} (hN : #A ≤ N) :
    ∃ B : Finset ℤ, A ⊆ B ∧ #B = N ∧ Pos B ∧ Free 4 B := by
  induction N, hN using Nat.le_induction with
  | base => exact ⟨A, Subset.rfl, rfl, hA, hf⟩
  | succ n _ ih =>
    obtain ⟨B,hAB,hB,pB,fB⟩ := ih
    obtain ⟨m,hm⟩ := B.finite_toSet.bddAbove
    let r := 2 * |m| + 1
    have small : ∀ z ∈ B, 0 < z ∧ 2*z < r := by
      intro z hz
      have : z ≤ |m| := (hm hz).trans (le_abs_self m)
      exact ⟨pB z hz, by dsimp [r]; omega⟩
    have hr : 0 < r := by dsimp [r]; positivity
    have hr' : r ∉ B := fun h => by have := small r h; omega
    refine ⟨insert r B, hAB.trans (subset_insert ..), by rw [card_insert_of_notMem hr', hB], ?_, Free.four.mpr ?_⟩
    · intro z hz
      rcases mem_insert.mp hz with h|h
      · exact h.symm ▸ hr
      exact pB z h
    intro a d hd h0 h1 h2 h3
    have h3' := mem_insert.mp h3
    have hr3 : a+3*d ≤ r := by
      rcases h3' with h|h
      · omega
      have := small _ h
      omega
    have s0 := (mem_insert.mp h0).resolve_left (by omega)
    have s1 := (mem_insert.mp h1).resolve_left (by omega)
    have s2 := (mem_insert.mp h2).resolve_left (by omega)
    have l2 := small _ s2
    have l0 := small _ s0
    exact Free.four.mp fB a d hd s0 s1 s2 (h3'.resolve_left (by omega))

lemma counts_nonempty (N k : ℕ) (hk : 4 ≤ k) : (counts N k).Nonempty := by
  obtain ⟨A,_,hA,ha,hf⟩ := pad (A := ∅) (N := N) (by simp [Pos])
    (Free.four.mpr (by simp)) (by simp)
  exact ⟨_, A,hA,ha,hf.mono hk,rfl⟩

lemma maximum_attained (N k : ℕ) (hk : 4 ≤ k) :
    ∃ A : Finset ℤ, #A = N ∧ Pos A ∧ Free k A ∧ F N k = #(triples A) + 1 := by
  obtain ⟨A,hA,ha,hf,he⟩ := (Nat.sSup_mem (counts_nonempty N k hk) ⟨_, count_bdd N k⟩ : sSup (counts N k) ∈ counts N k)
  exact ⟨A,hA,ha,hf,congrArg Nat.succ he.symm⟩

lemma threshold_iff {N k r : ℕ} (hk : 4 ≤ k) :
    F N k ≤ r ↔ ∀ A : Finset ℤ, #A = N → Pos A → r ≤ #(triples A) →
      ∃ a d : ℤ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ A := by
  constructor
  · intro h A hA hp hr
    by_contra! hn
    have hf : Free k A := by
      intro a d hd ha
      obtain ⟨i,hi,hn⟩ := hn a d hd
      exact hn (ha i hi)
    have hm : #(triples A) ≤ sSup (counts N k) :=
      le_csSup ⟨_,count_bdd N k⟩ ⟨A,hA,hp,hf,rfl⟩
    unfold F at h
    omega
  intro h
  obtain ⟨A,hA,hp,hf,he⟩ := maximum_attained N k hk
  by_contra! hn
  obtain ⟨a,d,hd,ha⟩ := h A hA hp (by omega)
  exact hf a d hd ha

lemma F_upper (N k : ℕ) (hk : 4 ≤ k) : F N k ≤ N^2 + 1 := by
  obtain ⟨A,hA,hp,hf,he⟩ := maximum_attained N k hk
  rw [he]
  exact Nat.add_le_add_right (count_bdd N k (show #(triples A) ∈ counts N k from ⟨A,hA,hp,hf,rfl⟩)) _

lemma lower_of_set {A : Finset ℤ} {N k : ℕ} (hk : 4 ≤ k) (hA : #A ≤ N)
    (hp : Pos A) (hf : Free 4 A) : #(triples A) < F N k := by
  obtain ⟨B,hAB,hB,pB,fB⟩ := pad hp hf hA
  have h : triples A ⊆ triples B := by
    rintro ⟨x,z⟩ h
    obtain ⟨⟨hx,hz⟩,hlt,y,hy,he⟩ := mem_triples.mp h
    exact mem_triples.mpr ⟨⟨hAB hx,hAB hz⟩,hlt,y,hAB hy,he⟩
  exact Nat.lt_succ_of_le ((card_le_card h).trans (le_csSup (s := counts N k)
    ⟨_,count_bdd N k⟩ ⟨B,hB,pB,fB.mono hk,rfl⟩))

end JSP173
