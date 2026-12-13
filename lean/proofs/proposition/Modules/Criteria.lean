import Bridge

namespace BipartiteEnumeration

def every {α : Type} (l : List α) (p : α → Bool) : Bool := allTrue (l.map p)
def someEntry {α : Type} (l : List α) (p : α → Bool) : Bool :=
  !every l (fun a => !p a)

theorem every_spec {α : Type} (l : List α) (p : α → Bool) :
    every l p = true ↔ ∀ a ∈ l, p a = true := allTrue_map l p

theorem someEntry_spec {α : Type} (l : List α) (p : α → Bool) :
    someEntry l p = true ↔ ∃ a ∈ l, p a = true := by
  simp [someEntry, ← Bool.not_eq_true, every_spec]

def memberB (s : List ℕ) (i : ℕ) := !(s.idxOf i == s.length)

def bip (n : ℕ) (e : Edges) : Bool :=
  someEntry (vertices n) fun s =>
    someEntry (vertices n) fun t =>
      independent e s && (independent e t &&
        every (List.range n) fun i => memberB s i || memberB t i)

theorem memberB_spec (s : List ℕ) (i : ℕ) : memberB s i = true ↔ i ∈ s := by
  simp [memberB, List.idxOf_eq_length_iff]

theorem bip_spec (n : ℕ) (e : Edges) :
    bip n e = true ↔ ∃ c : Fin n → Bool, ∀ u v, (fromList n e).Adj u v → c u ≠ c v := by
  simp only [bip, someEntry_spec, Bool.and_eq_true, every_spec, List.mem_range,
    Bool.or_eq_true, memberB_spec]
  constructor
  · rintro ⟨s, hs, t, ht, hi, hj, hcov⟩
    refine ⟨fun v => decide (v ∈ decode n s), ?_⟩
    intro u v hadj heq
    have equiv : u ∈ decode n s ↔ v ∈ decode n s := by simpa using heq
    by_cases h : u ∈ decode n s
    · exact (decode_independent hs e).mp hi u h v (equiv.mp h) hadj
    · exact (decode_independent ht e).mp hj u
        (mem_decode.mpr ((hcov _ u.isLt).resolve_left (mt mem_decode.mpr h))) v
        (mem_decode.mpr ((hcov _ v.isLt).resolve_left
          (mt mem_decode.mpr (mt equiv.mpr h)))) hadj
  · rintro ⟨c, hc⟩
    obtain ⟨s, hs, h₁⟩ := decode_surj (Finset.univ.filter fun i => c i = true)
    obtain ⟨t, ht, h₂⟩ := decode_surj (Finset.univ.filter fun i => c i = false)
    refine ⟨s, hs, t, ht, (decode_independent hs e).mpr ?_,
      (decode_independent ht e).mpr ?_, ?_⟩
    · rw [h₁]
      intro u hu v hv h
      exact hc u v h ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
    · rw [h₂]
      intro u hu v hv h
      exact hc u v h ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
    · intro i hi
      change (⟨i, hi⟩ : Fin n).val ∈ s ∨ (⟨i, hi⟩ : Fin n).val ∈ t
      rw [← mem_decode, ← mem_decode, h₁, h₂]
      cases h : c ⟨i, hi⟩ <;> simp [h]

def maxSize (n : ℕ) (e : Edges) (m : ℕ) : Bool :=
  (someEntry (vertices n) fun s => (s.length == m) && independent e s) &&
  (every (vertices n) fun s => (!independent e s) || decide (s.length ≤ m))

theorem maxSize_spec (n : ℕ) (e : Edges) (m : ℕ) :
    maxSize n e m = true ↔
      (∃ s : Finset (Fin n), s.card = m ∧ Independent (fromList n e) s) ∧
      (∀ s : Finset (Fin n), Independent (fromList n e) s → s.card ≤ m) := by
  simp only [maxSize, Bool.and_eq_true, someEntry_spec, every_spec, beq_iff_eq,
    Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨s, hs, hlen, hi⟩, hall⟩
    refine ⟨⟨decode n s, (decode_card hs).trans hlen, (decode_independent hs e).mp hi⟩, ?_⟩
    intro S h
    obtain ⟨t, ht, rfl⟩ := decode_surj S
    rw [decode_card ht]
    have h' := (decode_independent ht e).mpr h
    simpa [h'] using hall t ht
  · rintro ⟨⟨S, hcard, hi⟩, hall⟩
    obtain ⟨s, hs, rfl⟩ := decode_surj S
    refine ⟨⟨s, hs, (decode_card hs).symm.trans hcard, (decode_independent hs e).mpr hi⟩, ?_⟩
    intro t ht
    cases h : independent e t with
    | false => simp
    | true =>
      right
      rw [← decode_card ht]
      exact hall _ ((decode_independent ht e).mp h)

def orderedCounts (l : List ℕ) (n : ℕ) (e : Edges) : Bool :=
  every (List.range l.length) fun i => every (List.range l.length) fun j =>
    (!decide (i ≤ j)) || decide (listCount n e (l.getD i 0) ≤ listCount n e (l.getD j 0))

theorem orderedCounts_spec {m : ℕ} (π : Equiv.Perm (Fin m)) (n : ℕ) (e : Edges) :
    orderedCounts (word π) n e = true ↔
      Monotone (fun j => Count (fromList n e) ((π j).val + 1)) := by
  have len : (word π).length = m := by simp [word]
  have val (i : ℕ) (hi : i < m) : (word π).getD i 0 = (π ⟨i, hi⟩).val + 1 := by
    simp [word, List.getD, hi]
  simp only [orderedCounts, every_spec, List.mem_range, len, Bool.or_eq_true,
    decide_eq_true_eq, listCount_eq]
  constructor
  · intro h i j hij
    have hh : i.val ≤ j.val := hij
    have q := h i.val i.isLt j.val j.isLt
    rw [val i.val i.isLt, val j.val j.isLt] at q
    simpa [hh] using q
  · intro h i hi j hj
    by_cases hij : i ≤ j
    · right
      rw [val i hi, val j hj]
      exact h (show (⟨i, hi⟩ : Fin m) ≤ ⟨j, hj⟩ from hij)
    · simp [hij]

def valid (l : List ℕ) (n : ℕ) (e : Edges) : Bool :=
  bip n e && (maxSize n e l.length && orderedCounts l n e)

theorem valid_spec {m : ℕ} (π : Equiv.Perm (Fin m)) (n : ℕ) (e : Edges) :
    valid (word π) n e = true ↔ Realizes π (fromList n e) := by
  have len : (word π).length = m := by simp [word]
  simp only [valid, Bool.and_eq_true, len, bip_spec, maxSize_spec, orderedCounts_spec,
    Realizes, and_assoc]

def search (l : List ℕ) : Bool :=
  someEntry (List.range (2 * l.length + 1)) fun n =>
    decide (l.length ≤ n) && someEntry (edgeLists n) (valid l n)

theorem search_spec {m : ℕ} (π : Equiv.Perm (Fin m)) :
    search (word π) = true ↔ ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), Realizes π G := by
  have len : (word π).length = m := by simp [word]
  rw [bounded_iff]
  simp only [search, someEntry_spec, len, Bool.and_eq_true, decide_eq_true_eq,
    List.mem_range, Nat.lt_succ_iff, Finset.mem_Icc, valid_spec]
  constructor
  · rintro ⟨n, hhi, hlo, e, _, h⟩
    exact ⟨n, ⟨hlo, hhi⟩, fromList n e, h⟩
  · rintro ⟨n, ⟨hlo, hhi⟩, G, h⟩
    obtain ⟨e, he, rfl⟩ := edgeLists_surj G
    exact ⟨n, hhi, hlo, e, he, h⟩

end BipartiteEnumeration
