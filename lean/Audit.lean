import Research.Starting
import Research.Small
import Research.Relation
import Research.FibreBound
import Research.Angular

#print Bukh.doubling
#print Bukh.Covers
#print Bukh.Prefix.part
#print Bukh.Prefix.seen
#print Bukh.Prefix.Path
#check Bukh.Prefix.select
#check Bukh.Prefix.bounded
#print axioms Bukh.Prefix.select
#print axioms Bukh.Prefix.bounded
#print Bukh.Prefix.Savings
#check Bukh.Prefix.finish
#print Bukh.Rank.ProperBox
#print Bukh.Rank.Cost
#print Bukh.Rank.State
#print Bukh.Rank.Goal
#print Bukh.Rank.Inputs
#print Bukh.Rank.RankBound
#check Bukh.Rank.rank_of_inputs
#print axioms Bukh.Prefix.finish
#print axioms Bukh.Rank.rank_of_inputs

#print Bukh.Grid
#print Bukh.Rank.kappa
#print Bukh.Rank.target
#print Bukh.Rank.scaleR
#print Bukh.Rank.factor
#print Bukh.Rank.Start
#print Bukh.Rank.CompanionCover
#print Bukh.Rank.Frame
#print Bukh.Rank.IsDown
#print Bukh.Rank.weight
#print Bukh.Rank.expansionWeight
#print Bukh.Rank.projectedCount
#print Bukh.Rank.AxisMass
#print Bukh.Rank.ClusterMass
#print Bukh.Rank.Cluster
#print Bukh.Rank.Windows
#print Bukh.Rank.WindowEstimates
#print Bukh.Rank.Layers.PairExpansion
#print Bukh.Rank.InputMass
#print Bukh.Rank.OutputMass
#print Bukh.Rank.FibreBound.Data
#print Bukh.Rank.CellEstimates
#print Bukh.Rank.MovingWindows

#check Bukh.starting_cover
#print axioms Bukh.starting_cover
#check Bukh.Rank.companion_cover
#print axioms Bukh.Rank.companion_cover
#check Bukh.Rank.inner_box
#print axioms Bukh.Rank.inner_box
#check Bukh.Rank.start_of_companion
#print axioms Bukh.Rank.start_of_companion
#check Bukh.Rank.starting_box
#print axioms Bukh.Rank.starting_box
#check Bukh.Rank.subgroup_box
#print axioms Bukh.Rank.subgroup_box
#check Bukh.Rank.shrink_box
#print axioms Bukh.Rank.shrink_box
#check Bukh.Rank.pack_cover
#print axioms Bukh.Rank.pack_cover
#check Bukh.Rank.normalize_cover
#print axioms Bukh.Rank.normalize_cover
#check Bukh.Rank.normalize_state
#print axioms Bukh.Rank.normalize_state
#check Bukh.Rank.logarithmic_rank
#print axioms Bukh.Rank.logarithmic_rank
#check Bukh.Rank.very_small_doubling
#print axioms Bukh.Rank.very_small_doubling

#check Bukh.Rank.weighted_transport
#print axioms Bukh.Rank.weighted_transport
#check Bukh.Rank.weight_sumset
#print axioms Bukh.Rank.weight_sumset
#check Bukh.Rank.exact_weight
#print axioms Bukh.Rank.exact_weight
#check Bukh.Rank.prefix_weight
#print axioms Bukh.Rank.prefix_weight
#check Bukh.Rank.rank_of_lift
#print axioms Bukh.Rank.rank_of_lift
#check Bukh.Rank.rank_in_one_box
#print axioms Bukh.Rank.rank_in_one_box

#check Bukh.Rank.Projection.project_relations
#print axioms Bukh.Rank.Projection.project_relations
#check Bukh.Rank.Projection.relation_gap
#print axioms Bukh.Rank.Projection.relation_gap
#check Bukh.Rank.Projection.project_grid_ball
#print axioms Bukh.Rank.Projection.project_grid_ball
#check Bukh.Rank.project_box
#print axioms Bukh.Rank.project_box
#check Bukh.Rank.Dual.minima_product
#print axioms Bukh.Rank.Dual.minima_product
#check Bukh.Rank.Dual.frame_basis
#print axioms Bukh.Rank.Dual.frame_basis
#check Bukh.Rank.Dual.angle_shifts
#print axioms Bukh.Rank.Dual.angle_shifts
#check Bukh.Rank.Dual.character
#print axioms Bukh.Rank.Dual.character
#check Bukh.Rank.Dual.window_sum
#print axioms Bukh.Rank.Dual.window_sum
#check Bukh.Rank.Dual.tail_height
#print axioms Bukh.Rank.Dual.tail_height
#check Bukh.Rank.Dual.projection_flags
#print axioms Bukh.Rank.Dual.projection_flags

#check Bukh.Rank.Layers.total_mass
#print axioms Bukh.Rank.Layers.total_mass
#check Bukh.Rank.Layers.expansion_bound
#print axioms Bukh.Rank.Layers.expansion_bound
#check Bukh.Rank.Angular.cell_sum
#print axioms Bukh.Rank.Angular.cell_sum
#check Bukh.Rank.Angular.cyclic_carry
#print axioms Bukh.Rank.Angular.cyclic_carry
#check Bukh.Rank.Angular.angular_torus
#print axioms Bukh.Rank.Angular.angular_torus
#check Bukh.Rank.Angular.pair_expansion
#print axioms Bukh.Rank.Angular.pair_expansion
#check Bukh.Rank.input_mass
#print axioms Bukh.Rank.input_mass
#check Bukh.Rank.output_mass
#print axioms Bukh.Rank.output_mass

#check Bukh.Rank.downset_union_card
#print axioms Bukh.Rank.downset_union_card
#check Bukh.Rank.FibreBound.projected_fibre
#print axioms Bukh.Rank.FibreBound.projected_fibre
#check Bukh.Rank.FibreBound.integrated_fibre
#print axioms Bukh.Rank.FibreBound.integrated_fibre
#check Bukh.Rank.FibreBound.axis_mass_of_lifts
#print axioms Bukh.Rank.FibreBound.axis_mass_of_lifts
#check Bukh.Rank.Frame.cut_proper
#print axioms Bukh.Rank.Frame.cut_proper
#check Bukh.Rank.Frame.fibre_cover
#print axioms Bukh.Rank.Frame.fibre_cover
#check Bukh.Rank.prefix_ruzsa
#print axioms Bukh.Rank.prefix_ruzsa
#check Bukh.Rank.cluster_mass
#print axioms Bukh.Rank.cluster_mass
#check Bukh.Rank.axis_saving
#print axioms Bukh.Rank.axis_saving
#check Bukh.Rank.relation_saving
#print axioms Bukh.Rank.relation_saving
#check Bukh.Rank.savings_of_windows
#print axioms Bukh.Rank.savings_of_windows

#check Bukh.Rank.inputs_of_windows
#print axioms Bukh.Rank.inputs_of_windows
#check Bukh.Rank.rank_of_windows
#print axioms Bukh.Rank.rank_of_windows
#check Bukh.Rank.windows_of_cells
#print axioms Bukh.Rank.windows_of_cells
#check Bukh.Rank.rank_of_cells
#print axioms Bukh.Rank.rank_of_cells
#check Bukh.Rank.rank_of_moving_windows
#print axioms Bukh.Rank.rank_of_moving_windows
#check Bukh.Rank.Dual.tail_cover
#print axioms Bukh.Rank.Dual.tail_cover
#check Bukh.Rank.Dual.projected_tail_cover
#print axioms Bukh.Rank.Dual.projected_tail_cover
#check Bukh.Rank.Dual.cluster_cover
#print axioms Bukh.Rank.Dual.cluster_cover
#check Bukh.Rank.Dual.grid_cluster_cover
#print axioms Bukh.Rank.Dual.grid_cluster_cover
#check Bukh.Rank.Dual.cluster_of_lifts
#print axioms Bukh.Rank.Dual.cluster_of_lifts
