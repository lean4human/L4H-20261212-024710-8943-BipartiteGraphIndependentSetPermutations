import Mathlib

namespace BipartiteEnumeration

def Independent {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, ¬ G.Adj u v

noncomputable def Count {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℕ :=
  Nat.card {s : Finset (Fin n) // s.card = k ∧ Independent G s}

instance {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s : Finset (Fin n)) :
    Decidable (Independent G s) := by
  unfold Independent
  infer_instance

def countBySearch {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun s : Finset (Fin n) => s.card = k ∧ Independent G s)).card

theorem countBySearch_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    countBySearch G k = Count G k := by
  unfold Count countBySearch
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

def Realizes {m n : ℕ} (π : Equiv.Perm (Fin m)) (G : SimpleGraph (Fin n)) : Prop :=
  (∃ c : Fin n → Bool, ∀ u v, G.Adj u v → c u ≠ c v) ∧
  (∃ s : Finset (Fin n), s.card = m ∧ Independent G s) ∧
  (∀ s : Finset (Fin n), Independent G s → s.card ≤ m) ∧
  Monotone (fun j : Fin m => Count G ((π j).val + 1))

theorem order_bounds {m n : ℕ} {π : Equiv.Perm (Fin m)} {G : SimpleGraph (Fin n)}
    (h : Realizes π G) : m ≤ n ∧ n ≤ 2 * m := by
  obtain ⟨⟨c, hc⟩, ⟨s, hs, _⟩, hmax, _⟩ := h
  constructor
  · simpa [hs] using Finset.card_le_univ s
  · let p := fun v => c v = true
    have h₁ := hmax (Finset.univ.filter p) (by
      intro u hu v hv hadj
      exact hc u v hadj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm))
    have h₂ := hmax (Finset.univ.filter (fun v => ¬ p v)) (by
      intro u hu v hv hadj
      have hcu : c u ≠ true := (Finset.mem_filter.mp hu).2
      have hcv : c v ≠ true := (Finset.mem_filter.mp hv).2
      exact hc u v hadj (by simp_all only [Bool.not_eq_true]))
    have he := Finset.card_filter_add_card_filter_not (s := Finset.univ) p
    rw [Finset.card_univ, Fintype.card_fin] at he
    omega

theorem bounded_iff {m : ℕ} (π : Equiv.Perm (Fin m)) :
    (∃ n : ℕ, ∃ G : SimpleGraph (Fin n), Realizes π G) ↔
    ∃ n ∈ Finset.Icc m (2 * m), ∃ G : SimpleGraph (Fin n), Realizes π G := by
  constructor
  · rintro ⟨n, G, h⟩
    exact ⟨n, Finset.mem_Icc.mpr (order_bounds h), G, h⟩
  · rintro ⟨n, _, G, h⟩
    exact ⟨n, G, h⟩

def graph {n : ℕ} (edges : Finset (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun i j => (i,j) ∈ edges)

instance {n : ℕ} (edges : Finset (Fin n × Fin n)) : DecidableRel (graph edges).Adj := by
  intro i j
  unfold graph SimpleGraph.fromRel
  dsimp
  infer_instance

theorem graph_surjective {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ edges, graph edges = G := by
  classical
  refine ⟨Finset.univ.filter (fun p : Fin n × Fin n => G.Adj p.1 p.2), ?_⟩
  ext u v
  simp only [graph, SimpleGraph.fromRel_adj, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => h.2.elim id (fun e => e.symm), fun e => ⟨e.ne, Or.inl e⟩⟩

def test (l : List ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Bool :=
  decide ((∃ c : Fin n → Bool, ∀ u v, G.Adj u v → c u ≠ c v) ∧
    (∃ s : Finset (Fin n), s.card = l.length ∧ Independent G s) ∧
    (∀ s : Finset (Fin n), Independent G s → s.card ≤ l.length) ∧
    (∀ i j : Fin l.length, i ≤ j →
      countBySearch G (l[i.val]?.getD 0) ≤ countBySearch G (l[j.val]?.getD 0)))

def testSize (l : List ℕ) (n : ℕ) : Bool :=
  decide (∃ edges : Finset (Fin n × Fin n), test l (graph edges) = true)

def classify (l : List ℕ) : Bool :=
  (List.range (2 * l.length + 1)).any (fun n => decide (l.length ≤ n) && testSize l n)

def word {m : ℕ} (π : Equiv.Perm (Fin m)) := List.ofFn (fun i => (π i).val + 1)

theorem test_spec {m n : ℕ} (π : Equiv.Perm (Fin m)) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : test (word π) G = true ↔ Realizes π G := by
  have len : (word π).length = m := by simp [word]
  have val (i : Fin m) : (word π)[i.val]?.getD 0 = (π i).val + 1 := by
    simp [word, i.isLt]
  rw [test, decide_eq_true_eq]
  simp only [len, countBySearch_eq, Realizes]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro h i j hij
    have a := h (i.cast len.symm) (j.cast len.symm) hij
    simpa only [Fin.val_cast, val] using a
  · intro h i j hij
    have a := val (i.cast len)
    have b := val (j.cast len)
    simp only [Fin.val_cast] at a b
    rw [a, b]
    exact h (show i.cast len ≤ j.cast len from hij)

theorem classify_spec {m : ℕ} (π : Equiv.Perm (Fin m)) :
    classify (word π) = true ↔ ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), Realizes π G := by
  rw [classify, List.any_eq_true, bounded_iff]
  have len : (word π).length = m := by simp [word]
  simp only [List.mem_range, Nat.lt_succ_iff, Bool.and_eq_true, decide_eq_true_eq,
    testSize, test_spec, len, Finset.mem_Icc]
  constructor
  · rintro ⟨n, hi, lo, edges, h⟩
    exact ⟨n, ⟨lo, hi⟩, graph edges, h⟩
  · rintro ⟨n, ⟨lo, hi⟩, G, h⟩
    obtain ⟨edges, rfl⟩ := graph_surjective G
    exact ⟨n, hi, lo, edges, h⟩

end BipartiteEnumeration
