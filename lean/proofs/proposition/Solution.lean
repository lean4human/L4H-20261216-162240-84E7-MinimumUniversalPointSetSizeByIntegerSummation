import Target
import BoundedGrid

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  by_cases hn : n ≤ 1
  · exact IntegerDrawing.small_formula hn
  · exact IntegerDrawing.formula_of_boundedOrderTypes
      (IntegerDrawing.bounded_orderTypes_of_large hn)
