import ModularBoxes.Interfaces
import ModularBoxes.Witness
import ModularBoxes.RealBounds
import ModularBoxes.RealMoment
import ModularBoxes.Sharpness

/- The two propositions below are explicit arguments. The geometric proofs
   in the paper and in Davidson–Wooley are outside this development. -/
open ModularBoxes

#print TwoDimVojtaReduction
#print CurveIntegralParametrisation

/- Geometric interfaces and nonempty examples -/
#check reduction_interface_exact
#print axioms reduction_interface_exact
#check curve_interface_exact
#print axioms curve_interface_exact
#check reduction_witness
#print axioms reduction_witness
#check curve_witness
#print axioms curve_witness

/- Arithmetic reduction to polynomial pieces -/
#check SmoothHit.certificate
#print axioms SmoothHit.certificate
#check Lifted.rect_equation
#print axioms Lifted.rect_equation
#check rect_reduction
#print axioms rect_reduction
#check box_reduction
#print axioms box_reduction
#check divisor_cost
#print axioms divisor_cost

/- Theorem 2, including the rectangle refinement -/
#check squarefree_rectangles
#print axioms squarefree_rectangles
#check squarefree_small
#print axioms squarefree_small
#check squarefree_boxes
#print axioms squarefree_boxes
#check cilleruelo_garaev
#print axioms cilleruelo_garaev
#check prime_boxes
#print axioms prime_boxes

/- Corollary 3 -/
#check character_normalisation
#print axioms character_normalisation
#check fourth_identity
#print axioms fourth_identity
#check weighted_reciprocal_fourth
#print axioms weighted_reciprocal_fourth

/- Theorem 4 -/
#check detBudget_avoids
#print axioms detBudget_avoids
#check detBudget_contains
#print axioms detBudget_contains
#check curve_constant
#print axioms curve_constant
#check superelliptic_small
#print axioms superelliptic_small
#check superelliptic_boxes
#print axioms superelliptic_boxes
#check linear_curve_lower
#print axioms linear_curve_lower

/- Theorem 5, including the local argument in a splitting field -/
#check near_root
#print axioms near_root
#check padic_clustering
#print axioms padic_clustering
#check ballExp_iff
#print axioms ballExp_iff
#check cluster_local
#print axioms cluster_local
#check cluster_dvd
#print axioms cluster_dvd
#check cluster_classes
#print axioms cluster_classes
#check arch_class
#print axioms arch_class
#check rescaled_size
#print axioms rescaled_size
#check kerr_mohammadi
#print axioms kerr_mohammadi
#check kerr_mohammadi_threshold
#print axioms kerr_mohammadi_threshold

/- Unconditional optimality and scope -/
#check monomial_lower
#print axioms monomial_lower
#check integral_lower
#print axioms integral_lower
#check threshold_sharp
#print axioms threshold_sharp
#check first_term_needed
#print axioms first_term_needed
#check second_term_needed
#print axioms second_term_needed
#check small_degree_absorption
#print axioms small_degree_absorption

/- Intervals with real endpoints -/
#check mem_realInterval
#print axioms mem_realInterval
#check realInterval_nat
#print axioms realInterval_nat
#check cilleruelo_garaev_real
#print axioms cilleruelo_garaev_real
#check squarefree_real
#print axioms squarefree_real
#check weighted_fourth_real
#print axioms weighted_fourth_real
#check superelliptic_real
#print axioms superelliptic_real
#check graph_real
#print axioms graph_real
#check threshold_real
#print axioms threshold_real
