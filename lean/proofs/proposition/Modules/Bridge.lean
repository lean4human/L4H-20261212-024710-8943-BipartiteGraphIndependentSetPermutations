import Bounds
import Enumeration

namespace BipartiteEnumeration

def decode (n : ℕ) (s : List ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => i.val ∈ s

@[simp] theorem mem_decode {n : ℕ} {s : List ℕ} {i : Fin n} :
    i ∈ decode n s ↔ i.val ∈ s := by simp [decode]

theorem bounded_mem {n : ℕ} {s : List ℕ} (hs : s ∈ vertices n)
    {i : ℕ} (hi : i ∈ s) : i < n :=
  List.mem_range.mp ((mem_subsets.mp hs).subset hi)

theorem decode_card {n : ℕ} {s : List ℕ} (hs : s ∈ vertices n) :
    (decode n s).card = s.length := by
  have hnd := (mem_subsets.mp hs).nodup List.nodup_range
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun i _ => i.val) (fun i hi => List.mem_toFinset.mpr
    (mem_decode.mp hi)) (fun i _ j _ h => Fin.ext h) ?_
  intro i hi
  have h := List.mem_toFinset.mp hi
  exact ⟨⟨i, bounded_mem hs h⟩, mem_decode.mpr h, rfl⟩

theorem decode_inj {n : ℕ} {s t : List ℕ} (hs : s ∈ vertices n) (ht : t ∈ vertices n)
    (h : decode n s = decode n t) : s = t := by
  apply (List.pairwise_lt_range.sublist (mem_subsets.mp hs)).eq_of_mem_iff
    (List.pairwise_lt_range.sublist (mem_subsets.mp ht))
  intro i
  by_cases hi : i < n
  · simpa using (show (⟨i, hi⟩ : Fin n) ∈ decode n s ↔ ⟨i, hi⟩ ∈ decode n t by rw [h])
  · exact iff_of_false (fun a => hi (bounded_mem hs a)) (fun a => hi (bounded_mem ht a))

theorem decode_surj {n : ℕ} (S : Finset (Fin n)) :
    ∃ s ∈ vertices n, decode n s = S := by
  refine ⟨(List.range n).filter fun i => decide (i ∈ S.image Fin.val),
    mem_subsets.mpr List.filter_sublist, ?_⟩
  ext i
  simp [i.isLt, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, h⟩
    exact (Fin.ext h : a = i) ▸ ha
  · exact fun hi => ⟨i, hi, rfl⟩

def fromList (n : ℕ) (e : Edges) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun i j => (i.val, j.val) ∈ e

theorem decode_independent {n : ℕ} {s : List ℕ} (hs : s ∈ vertices n) (e : Edges) :
    independent e s = true ↔ Independent (fromList n e) (decode n s) := by
  rw [independent_spec]
  constructor
  · intro h i hi j hj hAdj
    rw [fromList, SimpleGraph.fromRel_adj] at hAdj
    have hn : i.val ≠ j.val := fun he => hAdj.1 (Fin.ext he)
    exact hAdj.2.elim (h _ (mem_decode.mp hi) _ (mem_decode.mp hj) hn)
      (h _ (mem_decode.mp hj) _ (mem_decode.mp hi) hn.symm)
  · intro h i hi j hj hn he
    apply h ⟨i, bounded_mem hs hi⟩ (mem_decode.mpr hi)
      ⟨j, bounded_mem hs hj⟩ (mem_decode.mpr hj)
    rw [fromList, SimpleGraph.fromRel_adj]
    exact ⟨fun a => hn (congrArg Fin.val a), Or.inl he⟩

theorem listCount_eq (n : ℕ) (e : Edges) (k : ℕ) :
    listCount n e k = Count (fromList n e) k := by
  classical
  unfold listCount Count
  rw [countTrue_map, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hnd : (vertices n).Nodup := subsets_nodup List.nodup_range
  rw [← List.toFinset_card_of_nodup (hnd.filter _)]
  refine Finset.card_bij (fun s _ => decode n s) ?_ ?_ ?_
  · intro s hs
    simp only [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (decode_card hs.1).trans hs.2.1,
      (decode_independent hs.1 e).mp hs.2.2⟩
  · intro s hs t ht h
    exact decode_inj (List.mem_filter.mp (List.mem_toFinset.mp hs)).1
      (List.mem_filter.mp (List.mem_toFinset.mp ht)).1 h
  · intro S hS
    obtain ⟨s, hs, rfl⟩ := decode_surj S
    obtain ⟨_, hk, hi⟩ := Finset.mem_filter.mp hS
    refine ⟨s, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hs, ?_⟩), rfl⟩
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨(decode_card hs).symm.trans hk, (decode_independent hs e).mpr hi⟩

theorem edgeLists_surj {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ e ∈ edgeLists n, fromList n e = G := by
  classical
  let p := fun a : ℕ × ℕ =>
    ∃ i j : Fin n, i.val = a.1 ∧ j.val = a.2 ∧ G.Adj i j
  let e := (pairs n).filter fun a => decide (p a)
  have he (i j : Fin n) : (i.val, j.val) ∈ e ↔ G.Adj i j := by
    simp only [e, List.mem_filter, mem_pairs, decide_eq_true_eq]
    constructor
    · rintro ⟨_, a, b, ha, hb, h⟩
      have ha' : a = i := Fin.ext ha
      have hb' : b = j := Fin.ext hb
      exact ha' ▸ hb' ▸ h
    · exact fun h => ⟨⟨i.isLt, j.isLt⟩, i, j, rfl, rfl, h⟩
  refine ⟨e, mem_subsets.mpr List.filter_sublist, ?_⟩
  ext i j
  rw [fromList, SimpleGraph.fromRel_adj, he, he]
  exact ⟨fun h => h.2.elim id (fun a => a.symm), fun h => ⟨h.ne, Or.inl h⟩⟩

end BipartiteEnumeration
