import Target
import RecursiveSearch

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨BipartiteEnumeration.search, BipartiteEnumeration.search_pr.to_comp, ?_⟩
  intro m π
  exact BipartiteEnumeration.search_spec π
