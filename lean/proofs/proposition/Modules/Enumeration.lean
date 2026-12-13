import Mathlib

namespace BipartiteEnumeration

variable {α : Type} [Primcodable α]

def subsets (l : List α) : List (List α) :=
  l.foldr (fun x acc => acc ++ acc.map (List.cons x)) [[]]

theorem subsets_primrec : Primrec (@subsets α) := by
  unfold subsets
  refine Primrec.list_foldr (h := fun (_ : List α) (p : α × List (List α)) =>
    p.2 ++ p.2.map (List.cons p.1)) Primrec.id (Primrec.const [[]]) ?_
  refine Primrec.to₂ (f := fun q : List α × α × List (List α) =>
    q.2.2 ++ q.2.2.map (List.cons q.2.1)) ?_
  exact Primrec.list_append.comp (Primrec.snd.comp Primrec.snd)
    (Primrec.list_map (g := fun q => List.cons q.2.1) (Primrec.snd.comp Primrec.snd)
      (Primrec.to₂ (Primrec.list_cons.comp
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)))

omit [Primcodable α] in
theorem mem_subsets {s l : List α} : s ∈ subsets l ↔ s.Sublist l := by
  induction l generalizing s with
  | nil => simp [subsets]
  | cons x l ih =>
    change s ∈ subsets l ++ (subsets l).map (List.cons x) ↔ _
    rw [List.mem_append, List.mem_map, ih]
    constructor
    · rintro (h | ⟨t, ht, rfl⟩)
      · exact h.cons x
      · exact (ih.mp ht).cons_cons x
    · intro h
      cases h with
      | cons _ h => exact Or.inl h
      | cons_cons _ h => exact Or.inr ⟨_, ih.mpr h, rfl⟩

omit [Primcodable α] in
theorem subsets_length (l : List α) : (subsets l).length = 2 ^ l.length := by
  induction l with
  | nil => simp [subsets]
  | cons x l ih =>
    change (subsets l ++ (subsets l).map (List.cons x)).length = _
    rw [List.length_append, List.length_map, ih, List.length_cons, pow_succ, Nat.mul_two]

omit [Primcodable α] in
theorem subsets_nodup {l : List α} (h : l.Nodup) : (subsets l).Nodup := by
  induction l with
  | nil => simp [subsets]
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := List.nodup_cons.mp h
    change (subsets l ++ (subsets l).map (List.cons x)).Nodup
    refine List.nodup_append.mpr ⟨ih hl, (ih hl).map (by intro a b e; exact (List.cons.inj e).2), ?_⟩
    intro s hs u hmap heq
    subst u
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hmap
    exact hx ((mem_subsets.mp hs).subset (by simp))

def vertices (n : ℕ) := subsets (List.range n)

def pairs (n : ℕ) :=
  (List.range n).flatMap fun i => (List.range n).map fun j => (i, j)

def edgeLists (n : ℕ) := subsets (pairs n)

theorem vertices_primrec : Primrec vertices :=
  subsets_primrec.comp Primrec.list_range

theorem pairs_primrec : Primrec pairs := by
  unfold pairs
  refine Primrec.list_flatMap (g := fun n i => (List.range n).map fun j => (i,j))
    Primrec.list_range ?_
  exact Primrec.to₂ (Primrec.list_map (g := fun (q : ℕ × ℕ) (j : ℕ) => (q.2,j))
    (Primrec.list_range.comp Primrec.fst)
    (Primrec.to₂ (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)))

theorem edgeLists_primrec : Primrec edgeLists :=
  subsets_primrec.comp pairs_primrec

theorem mem_pairs {i j n : ℕ} : (i,j) ∈ pairs n ↔ i < n ∧ j < n := by
  simp [pairs]

def allTrue (bits : List Bool) : Bool :=
  bits.foldr (fun b acc => b && acc) true

theorem allTrue_primrec : Primrec allTrue :=
  Primrec.list_foldr (h := fun (_ : List Bool) (p : Bool × Bool) => p.1 && p.2)
    Primrec.id (Primrec.const true)
    (Primrec.to₂ (Primrec.and.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)))

omit [Primcodable α] in
theorem allTrue_map (l : List α) (p : α → Bool) :
    allTrue (l.map p) = true ↔ ∀ x ∈ l, p x = true := by
  induction l with
  | nil => simp [allTrue]
  | cons x xs ih =>
    change (p x && allTrue (xs.map p)) = true ↔ _
    simp [ih]

def countTrue (bits : List Bool) : ℕ :=
  bits.foldr (fun b acc => cond b (Nat.succ acc) acc) 0

theorem countTrue_primrec : Primrec countTrue :=
  Primrec.list_foldr (h := fun (_ : List Bool) (p : Bool × ℕ) =>
    cond p.1 (Nat.succ p.2) p.2) Primrec.id (Primrec.const 0)
    (Primrec.to₂ (Primrec.cond (Primrec.fst.comp Primrec.snd)
      (Primrec.succ.comp (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)))

omit [Primcodable α] in
theorem countTrue_map (l : List α) (p : α → Bool) :
    countTrue (l.map p) = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change cond (p x) (Nat.succ (countTrue (xs.map p))) (countTrue (xs.map p)) = _
    cases hx : p x <;> simp [hx, ih]

abbrev Edges := List (ℕ × ℕ)

def pairOK (e : Edges) (i j : ℕ) : Bool :=
  (i == j) || ((e.idxOf (i,j)) == e.length)

def independent (e : Edges) (s : List ℕ) : Bool :=
  allTrue (s.map fun i => allTrue (s.map (pairOK e i)))

theorem independent_spec (e : Edges) (s : List ℕ) :
    independent e s = true ↔ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (i,j) ∉ e := by
  simp only [independent, allTrue_map, pairOK, Bool.or_eq_true, beq_iff_eq]
  simp [List.idxOf_eq_length_iff, or_iff_not_imp_left]

def listCount (n : ℕ) (e : Edges) (k : ℕ) : ℕ :=
  countTrue ((vertices n).map fun s => (s.length == k) && independent e s)

theorem pairOK_primrec : Primrec (fun p : Edges × ℕ × ℕ => pairOK p.1 p.2.1 p.2.2) := by
  unfold pairOK
  exact Primrec.or.comp
    (Primrec.beq.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
    (Primrec.beq.comp (Primrec.list_idxOf.comp Primrec.snd Primrec.fst)
      (Primrec.list_length.comp Primrec.fst))

theorem independent_primrec : Primrec₂ independent := by
  unfold independent
  refine Primrec.to₂ (f := fun p : Edges × List ℕ =>
    allTrue (p.2.map fun i => allTrue (p.2.map (pairOK p.1 i)))) ?_
  refine allTrue_primrec.comp (Primrec.list_map (g := fun p i =>
    allTrue (p.2.map (pairOK p.1 i))) Primrec.snd ?_)
  refine Primrec.to₂ (f := fun q : (Edges × List ℕ) × ℕ =>
    allTrue (q.1.2.map (pairOK q.1.1 q.2))) ?_
  exact allTrue_primrec.comp (Primrec.list_map
    (g := fun q j => pairOK q.1.1 q.2 j) (Primrec.snd.comp Primrec.fst)
    (Primrec.to₂ (pairOK_primrec.comp (Primrec.pair
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)))))

theorem listCount_primrec :
    Primrec (fun p : ℕ × Edges × ℕ => listCount p.1 p.2.1 p.2.2) := by
  unfold listCount
  refine countTrue_primrec.comp (Primrec.list_map
    (g := fun (p : ℕ × Edges × ℕ) (s : List ℕ) =>
      (s.length == p.2.2) && independent p.2.1 s)
    (vertices_primrec.comp Primrec.fst) ?_)
  exact Primrec.to₂ (Primrec.and.comp
    (Primrec.beq.comp (Primrec.list_length.comp Primrec.snd)
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
    (independent_primrec.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      Primrec.snd))

end BipartiteEnumeration
