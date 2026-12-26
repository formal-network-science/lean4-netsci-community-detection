module

public import Mathlib.Data.Fintype.Card

/-! # Local moving

The nodes of a network, or the parts of a partition of them, take turns: each one makes a move that
strictly increases a quality function, or stays when none of its moves does. Two facts depend on
nothing else, neither on the quality function nor on the rule that chooses among the moves. A round
of turns that does not increase the quality changes nothing, and then no move is a gain
(`IsLocalMoving.eq_or_lt`). The turns stop at such a state, after at most as many rounds as there
are states, whatever the order of each round (`IsLocalMoving.opt_of_card_le`).

It is the first phase of the Louvain algorithm (V. D. Blondel, J.-L. Guillaume, R. Lambiotte,
E. Lefebvre, 2008) and the core of the algorithms built on it. -/

@[expose] public section

namespace NetSciCommunityDetection

variable {ι α β : Type*} {step : ι → α → α → Prop} {l l' : List ι} {x y : α}

/-- `Turns step l x y`: the turns of the entries of the list `l`, in order, can lead from the state
`x` to the state `y`. -/
def Turns (step : ι → α → α → Prop) : List ι → α → α → Prop
  | [], x, y => y = x
  | i :: l, x, y => ∃ z, step i x z ∧ Turns step l z y

theorem turns_append :
    Turns step (l ++ l') x y ↔ ∃ z, Turns step l x z ∧ Turns step l' z y := by
  induction l generalizing x with
  | nil => simp [Turns]
  | cons i l ih => simp only [List.cons_append, Turns, ih]; tauto

/-- The turns of a local moving phase: `opt i x` says that no move of `i` increases the quality `f`
of the state `x`. Then the turn of `i` keeps `x`. Otherwise it strictly increases the quality. -/
structure IsLocalMoving [Preorder β] (step : ι → α → α → Prop) (opt : ι → α → Prop) (f : α → β) :
    Prop where
  exists_step (i : ι) (x : α) : ∃ y, step i x y
  eq_of_opt {i : ι} {x y : α} : step i x y → opt i x → y = x
  lt_of_not_opt {i : ι} {x y : α} : step i x y → ¬ opt i x → f x < f y

namespace IsLocalMoving

variable [Preorder β] {opt : ι → α → Prop} {f : α → β} (h : IsLocalMoving step opt f)
include h

theorem exists_turns (l : List ι) (x : α) : ∃ y, Turns step l x y := by
  induction l generalizing x with
  | nil => exact ⟨x, rfl⟩
  | cons i l ih =>
    obtain ⟨z, hz⟩ := h.exists_step i x
    exact (ih z).imp fun _ hy => ⟨z, hz, hy⟩

/-- Where no move is a gain, the turns change nothing. -/
theorem eq_of_forall_opt (hx : ∀ i, opt i x) (hy : Turns step l x y) : y = x := by
  induction l with
  | nil => exact hy
  | cons i l ih =>
    obtain ⟨z, hz, hy⟩ := hy
    exact ih (h.eq_of_opt hz (hx i) ▸ hy)

/-- The turns of a list change nothing, and then no move of an entry of the list is a gain, or they
strictly increase the quality. -/
theorem eq_or_lt (hy : Turns step l x y) : (y = x ∧ ∀ i ∈ l, opt i x) ∨ f x < f y := by
  induction l generalizing x with
  | nil => exact .inl ⟨hy, by simp⟩
  | cons i l ih =>
    obtain ⟨z, hz, hy⟩ := hy
    by_cases hi : opt i x
    · obtain rfl := h.eq_of_opt hz hi
      exact (ih hy).imp_left fun hl => ⟨hl.1, List.forall_mem_cons.2 ⟨hi, hl.2⟩⟩
    · have hlt := h.lt_of_not_opt hz hi
      exact .inr ((ih hy).elim (fun hl => hl.1 ▸ hlt) hlt.trans)

/-- **Local moving stops**: after as many rounds as there are states, in whatever orders, no move is
a gain. -/
theorem opt_of_card_le [Fintype α] {orders : ℕ → List ι} (ho : ∀ t i, i ∈ orders t) {t : ℕ}
    (ht : Fintype.card α ≤ t) (hy : Turns step ((List.range t).flatMap orders) x y) (i : ι) :
    opt i y := by
  classical
  -- each round before the end finds a state with a larger quality
  have key (t : ℕ) : ∀ y, Turns step ((List.range t).flatMap orders) x y → (∀ i, opt i y) ∨
      ∃ s : Finset α, s.card = t ∧ ∀ z ∈ s, f z < f y := by
    induction t with
    | zero => exact fun y _ => .inr ⟨∅, rfl, by simp⟩
    | succ t ih =>
      intro y hy
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, turns_append] at hy
      obtain ⟨z, hz, hy⟩ := hy
      rcases ih z hz with hopt | ⟨s, hs, hlt⟩
      · exact .inl (h.eq_of_forall_opt hopt hy ▸ hopt)
      · rcases h.eq_or_lt hy with ⟨rfl, hl⟩ | hzy
        · exact .inl fun i => hl i (ho t i)
        · refine .inr ⟨insert z s, ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem fun hzs => lt_irrefl _ (hlt z hzs), hs]
          · exact Finset.forall_mem_insert _ _ _ |>.2 ⟨hzy, fun w hw => (hlt w hw).trans hzy⟩
  refine (key t y hy).resolve_right (fun ⟨s, hs, hlt⟩ => ?_) i
  have := Finset.card_lt_univ_of_notMem fun hys => lt_irrefl _ (hlt y hys)
  omega

end IsLocalMoving

end NetSciCommunityDetection
