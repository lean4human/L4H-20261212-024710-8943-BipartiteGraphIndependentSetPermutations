import Criteria

namespace BipartiteEnumeration

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem every_pr {l : α → List β} (hl : Primrec l)
    (p : α × β → Bool) (hp : Primrec p) :
    Primrec (fun x => every (l x) (fun y => p (x, y))) :=
  allTrue_primrec.comp (Primrec.list_map hl hp.to₂)

theorem some_pr {l : α → List β} (hl : Primrec l)
    (p : α × β → Bool) (hp : Primrec p) :
    Primrec (fun x => someEntry (l x) (fun y => p (x, y))) :=
  Primrec.not.comp (every_pr hl _ (Primrec.not.comp hp))

theorem memberB_pr : Primrec₂ memberB :=
  Primrec.to₂ (Primrec.not.comp (Primrec.beq.comp
    (Primrec.list_idxOf.comp Primrec.snd Primrec.fst) (Primrec.list_length.comp Primrec.fst)))

theorem bip_pr : Primrec₂ bip := by
  refine Primrec.to₂ (f := fun q : ℕ × Edges => bip q.1 q.2) ?_
  unfold bip
  refine some_pr (vertices_primrec.comp Primrec.fst)
    (fun a => someEntry (vertices a.1.1) fun t =>
      independent a.1.2 a.2 && (independent a.1.2 t &&
        every (List.range a.1.1) fun i => memberB a.2 i || memberB t i)) ?_
  refine some_pr (vertices_primrec.comp (Primrec.fst.comp Primrec.fst))
    (fun a => independent a.1.1.2 a.1.2 && (independent a.1.1.2 a.2 &&
      every (List.range a.1.1.1) fun i => memberB a.1.2 i || memberB a.2 i)) ?_
  exact Primrec.and.comp
    (independent_primrec.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst))
    (Primrec.and.comp
      (independent_primrec.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
      (every_pr (Primrec.list_range.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        (fun a => memberB a.1.1.2 a.2 || memberB a.1.2 a.2)
        (Primrec.or.comp
          (memberB_pr.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
          (memberB_pr.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))))

theorem maxSize_pr : Primrec (fun q : ℕ × Edges × ℕ => maxSize q.1 q.2.1 q.2.2) := by
  unfold maxSize
  have vs : Primrec (fun q : ℕ × Edges × ℕ => vertices q.1) :=
    vertices_primrec.comp Primrec.fst
  have ind : Primrec (fun a : (ℕ × Edges × ℕ) × List ℕ => independent a.1.2.1 a.2) :=
    independent_primrec.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
  have size : Primrec (fun a : (ℕ × Edges × ℕ) × List ℕ => a.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  exact Primrec.and.comp
    (some_pr vs _ (Primrec.and.comp
      (Primrec.beq.comp (Primrec.list_length.comp Primrec.snd) size) ind))
    (every_pr vs _ (Primrec.or.comp (Primrec.not.comp ind)
      (Primrec.nat_le.decide.comp (Primrec.list_length.comp Primrec.snd) size)))

abbrev Inputs := List ℕ × ℕ × Edges

theorem ordered_pr :
    Primrec (fun a : Inputs => orderedCounts a.1 a.2.1 a.2.2) := by
  unfold orderedCounts
  have indices : Primrec (fun a : Inputs => List.range a.1.length) :=
    Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst)
  have counts (i : (Inputs × ℕ) × ℕ → ℕ) (hi : Primrec i) :
      Primrec (fun q : (Inputs × ℕ) × ℕ =>
        listCount q.1.1.2.1 q.1.1.2.2 (q.1.1.1.getD (i q) 0)) :=
    listCount_primrec.comp (Primrec.pair
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        ((Primrec.list_getD 0).comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) hi)))
  have first : Primrec (fun q : (Inputs × ℕ) × ℕ => q.1.2) :=
    Primrec.snd.comp Primrec.fst
  exact every_pr indices _ (every_pr (indices.comp Primrec.fst) _
    (Primrec.or.comp (Primrec.not.comp (Primrec.nat_le.decide.comp first Primrec.snd))
      (Primrec.nat_le.decide.comp (counts _ first) (counts _ Primrec.snd))))

theorem bip_input : Primrec (fun a : Inputs => bip a.2.1 a.2.2) :=
  bip_pr.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)

theorem max_args : Primrec (fun a : Inputs => (a.2.1, a.2.2, a.1.length)) :=
  Primrec.pair (Primrec.fst.comp Primrec.snd)
    (Primrec.pair (Primrec.snd.comp Primrec.snd) (Primrec.list_length.comp Primrec.fst))

theorem max_input : Primrec (fun a : Inputs => maxSize a.2.1 a.2.2 a.1.length) := by
  exact Primrec.comp (f := fun q : ℕ × Edges × ℕ => maxSize q.1 q.2.1 q.2.2)
    (g := fun a : Inputs => (a.2.1, a.2.2, a.1.length)) maxSize_pr max_args

theorem valid_pr : Primrec (fun a : Inputs => valid a.1 a.2.1 a.2.2) := by
  unfold valid
  exact (Primrec.and.comp bip_input (Primrec.and.comp max_input ordered_pr)).of_eq
    (fun _ => rfl)

theorem search_pr : Primrec search := by
  unfold search
  have lengths : Primrec (fun l : List ℕ => List.range (2 * l.length + 1)) :=
    Primrec.list_range.comp (Primrec.succ.comp
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.list_length))
  exact some_pr lengths _ (Primrec.and.comp
    (Primrec.nat_le.decide.comp (Primrec.list_length.comp Primrec.fst) Primrec.snd)
    (some_pr (edgeLists_primrec.comp Primrec.snd) _
      (valid_pr.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)))))

end BipartiteEnumeration
