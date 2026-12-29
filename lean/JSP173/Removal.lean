import JSP173.Basic
import HypergraphRemovalLemma.Partite
import Mathlib.Tactic.FinCases

open Finset HypergraphRemovalLemma
open scoped Pointwise
namespace JSP173.Removal

abbrev I := Fin 4
abbrev Tuple (B : Finset ℤ) := I → ↥B
variable {B : Finset ℤ}

def total (x : Tuple B) : ℤ := (x 0 : ℤ) + x 1 + x 2 + x 3

def moment (x : Tuple B) : ℤ := (x 1 : ℤ) + 2 * x 2 + 3 * x 3

def form (u v : ℤ) (x : Tuple B) (i : I) : ℤ :=
  moment x - v + (i.val : ℤ) * (u - total x)

def face (i : I) := univ.erase i

def H := univ.image face

def E (B : Finset ℤ) (u v : ℤ) (e : Finset I) : Set (Tuple B) :=
  {x | ∀ i, e = face i → form u v x i ∈ B}

def full (B : Finset ℤ) (u v : ℤ) : Set (Tuple B) :=
  {x | ∀ e ∈ H, x ∈ E B u v e}

lemma face_mem (i : I) : face i ∈ H := mem_image_of_mem _ (mem_univ _)

lemma form_dep (u v : ℤ) (i : I) :
    DependsOn (fun x : Tuple B => form u v x i) (face i) := by
  intro x y h
  have ee (j : I) (hj : j ≠ i) : x j = y j :=
    h _ (mem_erase.mpr ⟨hj,mem_univ _⟩)
  clear h
  fin_cases i
  · norm_num [form,moment,total,ee 1 (by decide),ee 2 (by decide),ee 3 (by decide)]
  · norm_num [form,moment,total,ee 0 (by decide),ee 2 (by decide),ee 3 (by decide)]
    omega
  · norm_num [form,moment,total,ee 0 (by decide),ee 1 (by decide),ee 3 (by decide)]
    omega
  · norm_num [form,moment,total,ee 0 (by decide),ee 1 (by decide),ee 2 (by decide)]
    omega

lemma dep (B : Finset ℤ) (u v : ℤ) (e : Finset I) (_ : e ∈ H) :
    DependsOn (· ∈ E B u v e) (e : Set I) := by
  intro x y h
  change (∀ i, e = face i → form u v x i ∈ B) = (∀ i, e = face i → form u v y i ∈ B)
  apply propext
  constructor <;> intro ha i he <;> subst e
  · rw [← (show form u v x i = form u v y i from form_dep u v i h)]
    exact ha i rfl
  · rw [(show form u v x i = form u v y i from form_dep u v i h)]
    exact ha i rfl

lemma total_eq {u v : ℤ} (hf : Free 4 B) {x : Tuple B} (hx : x ∈ full B u v) :
    total x = u := by
  have ha (i : I) : form u v x i ∈ B := hx _ (face_mem i) i rfl
  have h0 := ha 0
  have h1 := ha 1
  have h2 := ha 2
  have h3 := ha 3
  norm_num [form] at h0 h1 h2 h3
  by_contra hn
  rcases lt_or_gt_of_ne hn with h|h
  · exact Free.four.mp hf (moment x-v) (u-total x) (by omega) h0 h1 h2 h3
  apply Free.four.mp hf _ (total x-u) (by omega) h3
  · convert h2 using 1
    ring
  · convert h1 using 1
    ring
  · convert h0 using 1
    ring

lemma determined (i : I) {x y : Tuple B} (he : total x = total y)
    (h : ∀ j : I, j ≠ i → x j = y j) : x = y := by
  funext j
  by_cases hj : j = i
  · subst j
    apply Subtype.ext
    fin_cases i
    · simp only [total,h 1 (by decide),h 2 (by decide),h 3 (by decide)] at he
      change (x 0 : ℤ) = (y 0 : ℤ)
      omega
    · simp only [total,h 0 (by decide),h 2 (by decide),h 3 (by decide)] at he
      change (x 1 : ℤ) = (y 1 : ℤ)
      omega
    · simp only [total,h 0 (by decide),h 1 (by decide),h 3 (by decide)] at he
      change (x 2 : ℤ) = (y 2 : ℤ)
      omega
    · simp only [total,h 0 (by decide),h 1 (by decide),h 2 (by decide)] at he
      change (x 3 : ℤ) = (y 3 : ℤ)
      omega
  exact h j hj

/-- Fill a missing coordinate arbitrarily. The original tuple is recovered from its sum. -/
lemma inflate {U V : Set (Tuple B)} {u : ℤ} (i : I)
    (hU : ∀ x ∈ U, total x = u)
    (hV : ∀ x ∈ U, ∀ t : ↥B, Function.update x i t ∈ V) :
    U.ncard * #B ≤ V.ncard := by
  have hh : Set.univ.ncard (α := ↥B) = #B := by
    rw [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [← hh,← Set.ncard_prod]
  apply Set.ncard_le_ncard_of_injOn (fun p => Function.update p.1 i p.2)
  · rintro ⟨x,t⟩ h
    exact hV x h.1 t
  rintro ⟨x,t⟩ hx ⟨y,s⟩ hy h
  change Function.update x i t = Function.update y i s at h
  apply Prod.ext
  · apply determined i ((hU x hx.1).trans (hU y hy.1).symm)
    intro j hj
    simpa [Function.update_of_ne hj] using congrFun h j
  simpa using congrFun h i

noncomputable def cutoff (ε : ℝ) := ack (2 * Fintype.card I + 10) (Fintype.card I + ⌈1 / ε⌉₊)

/-- For fixed parameters, the full tuples are sparse and pairwise share no face. -/
lemma removal {ε : ℝ} (he : 0 < ε) (hf : Free 4 B) (hb : cutoff ε ≤ #B)
    (u v : ℤ) :
    ((full B u v).ncard : ℝ) * #B ≤ 4 * ε * (#B : ℝ)^4 := by
  let C := full B u v
  have fixed : ∀ x ∈ C, total x = u := fun _ h => total_eq hf h
  have hcount : (C.ncard : ℝ) ≤ (Fintype.card ↥B : ℝ) ^ Fintype.card I / cutoff ε := by
    have ht : 0 < cutoff ε := ack_pos _ _
    apply (le_div_iff₀ (by positivity : (0:ℝ) < cutoff ε)).mpr
    have hh := inflate (V := Set.univ) 0 fixed (fun _ _ _ => Set.mem_univ _)
    rw [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_coe] at hh
    rw [Fintype.card_coe]
    exact_mod_cast (Nat.mul_le_mul_left C.ncard hb).trans hh
  obtain ⟨E',hd,hf'⟩ := partite_hypergraph_removal he H (E B u v) (dep B u v) hcount
  let D := fun i => C \ E' (face i)
  have hD (i : I) : ((D i).ncard : ℝ) * #B ≤ ε * (#B : ℝ)^4 := by
    have hi := hd _ (face_mem i)
    have shrink : (D i).ncard * #B ≤ (E B u v (face i) \ E' (face i)).ncard := by
      apply inflate (U := D i) i (u := u) (fun x hx => fixed x hx.1)
      intro x hx t
      have ht : ∀ j ∈ (face i : Set I), x j = Function.update x i t j :=
        fun _ h => (Function.update_of_ne (mem_erase.mp h).1 _ x).symm
      constructor
      · exact Eq.mp (dep B u v _ (face_mem i) ht) (hx.1 _ (face_mem i))
      · exact fun h => hx.2 (Eq.mpr (hi.2.1 ht) h)
    have hreal : ((D i).ncard : ℝ) * #B ≤ (E B u v (face i) \ E' (face i)).ncard :=
      by exact_mod_cast shrink
    exact hreal.trans (by simpa only [Fintype.card_coe,I,Fintype.card_fin] using hi.2.2)
  have hsub : C ⊆ (D 0 ∪ D 1) ∪ (D 2 ∪ D 3) := by
    intro x hx
    obtain ⟨e,hm,hn⟩ := hf' x
    obtain ⟨i,_,rfl⟩ := mem_image.mp hm
    have h : x ∈ D i := ⟨hx,hn⟩
    fin_cases i
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hcard := (Set.ncard_le_ncard hsub).trans ((Set.ncard_union_le ..).trans
    (Nat.add_le_add (Set.ncard_union_le ..) (Set.ncard_union_le ..)))
  have hreal : (C.ncard : ℝ) ≤ ((D 0).ncard : ℝ) + (D 1).ncard +
      ((D 2).ncard + (D 3).ncard) := by exact_mod_cast hcard
  change (C.ncard : ℝ) * #B ≤ _
  linarith only [mul_le_mul_of_nonneg_right hreal (Nat.cast_nonneg (α := ℝ) #B),
    hD 0,hD 1,hD 2,hD 3]

end JSP173.Removal
