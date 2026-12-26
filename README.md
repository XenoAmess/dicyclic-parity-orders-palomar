# Complete order tests

Jin Xu · [Subgroup Permutability in Generalized Dicyclic Groups and Parity Limits](https://doi.org/10.5281/zenodo.25646228) · [ORCID](https://orcid.org/0009-0006-3097-0405)

Additional proof snapshot for preprint v1. These files extend the Lean proofs available in the original archive.

All even positions on invariant factors of order 2n for n up to 500. Includes ten subgroup order histograms.

Lean 4.37.1 with Std. Run `lake build Solution` and `lake comparator --json`.
Solution contains complete proofs for the statements listed below.
Challenge contains only statements with placeholders and their underlying definitions.
The comparator checks the named types and the actual proofs. A preflight is separate from registration.
Jin Xu planned the research, participated in formalization and checked the results. OpenAI Codex assisted in mathematical reasoning, writing, Lean proofs, testing and statement preparation.

## Targets for comparison

### Groups

[Dicyclic.Inversion.Base.minus](Solution.lean#L637), [Dicyclic.Inversion.Projection.label_eq_iff](Solution.lean#L1016), [Dicyclic.Inversion.Base.int_mem](Solution.lean#L1097), [Dicyclic.Inversion.Base.join](Solution.lean#L1186), [Dicyclic.Inversion.Base.join_le_iff](Solution.lean#L1201)

### GroupTypes

[Dicyclic.Types.prune](Solution.lean#L1751), [Dicyclic.Types.masks_cover](Solution.lean#L1785), [Dicyclic.Types.positive](Solution.lean#L1811), [Dicyclic.Types.Iso.order_eq](Solution.lean#L1918), [Dicyclic.Types.order_strict](Solution.lean#L1957), [Dicyclic.Types.rep_tag](Solution.lean#L1994), [Dicyclic.Types.order_tag](Solution.lean#L2000), [Dicyclic.Types.index_tag](Solution.lean#L2005), [Dicyclic.Types.below_iff](Solution.lean#L2011), [Dicyclic.Types.index_divides](Solution.lean#L2014), [Dicyclic.Types.homogeneous](Solution.lean#L2024)

### OrderTypes

[Dicyclic.OrderTypes.has_order](Solution.lean#L3140), [Dicyclic.OrderTypes.IsOrd.cyclic](Solution.lean#L3185)

### OrderChecks

[Dicyclic.OrderChecks.chain.lower](Solution.lean#L4674), [Dicyclic.OrderChecks.chain.prod](Solution.lean#L4683), [Dicyclic.OrderChecks.chain.divisor](Solution.lean#L4690), [Dicyclic.OrderChecks.mem_generate](Solution.lean#L4708), [Dicyclic.OrderChecks.nodup_map](Solution.lean#L4764), [Dicyclic.OrderChecks.nodup_flat](Solution.lean#L4768), [Dicyclic.OrderChecks.unique_generate](Solution.lean#L4781), [Dicyclic.OrderChecks.mem_positions](Solution.lean#L4809), [Dicyclic.OrderChecks.mem_tests](Solution.lean#L4824), [Dicyclic.OrderChecks.unique_tests](Solution.lean#L4836), [Dicyclic.OrderChecks.chain.last](Solution.lean#L4856), [Dicyclic.OrderChecks.chain.small](Solution.lean#L4872), [Dicyclic.OrderChecks.Coordinates.maximum](Solution.lean#L4893), [Dicyclic.OrderChecks.classified](Solution.lean#L4907), [Dicyclic.OrderChecks.coordinate](Solution.lean#L4957), [Dicyclic.OrderChecks.coordinate_check](Solution.lean#L4973), [Dicyclic.OrderChecks.chain.snoc](Solution.lean#L4983), [Dicyclic.OrderChecks.multiple](Solution.lean#L4991), [Dicyclic.OrderChecks.lift_generator](Solution.lean#L4996), [Dicyclic.OrderChecks.lift_chain](Solution.lean#L5009), [Dicyclic.OrderChecks.covers](Solution.lean#L5042), [Dicyclic.OrderChecks.realized](Solution.lean#L5106), [Dicyclic.OrderChecks.even_position](Solution.lean#L5118), [Dicyclic.OrderChecks.test_coverage](Solution.lean#L5136)

### OrderChecksTables

[Dicyclic.OrderChecks.display_spec](Solution.lean#L8287), [Dicyclic.OrderChecks.actual_spec](Solution.lean#L8292), [Dicyclic.OrderChecks.computed](Solution.lean#L8304), [Dicyclic.OrderChecks.cyclic_rows](Solution.lean#L8315), [Dicyclic.OrderChecks.graph_card](Solution.lean#L8331), [Dicyclic.OrderChecks.grid_rows](Solution.lean#L8335), [Dicyclic.OrderChecks.single_rows](Solution.lean#L8353), [Dicyclic.OrderChecks.short_rows](Solution.lean#L8358), [Dicyclic.OrderChecks.long_rows](Solution.lean#L8365), [Dicyclic.OrderChecks.middle_rows](Solution.lean#L8377), [Dicyclic.OrderChecks.square_rows](Solution.lean#L8391), [Dicyclic.OrderChecks.nine_frame](Solution.lean#L8403), [Dicyclic.OrderChecks.elementary_nine](Solution.lean#L8421), [Dicyclic.OrderChecks.cube_rows](Solution.lean#L8438), [Dicyclic.OrderChecks.pair_rows](Solution.lean#L8453), [Dicyclic.OrderChecks.killed_fin](Solution.lean#L8459), [Dicyclic.OrderChecks.all_torsion](Solution.lean#L8466), [Dicyclic.OrderChecks.pair_39](Solution.lean#L8470), [Dicyclic.OrderChecks.triple_3](Solution.lean#L8480), [Dicyclic.OrderChecks.odd_rows](Solution.lean#L8493), [Dicyclic.OrderChecks.pair_card](Solution.lean#L8533), [Dicyclic.OrderChecks.triple_card](Solution.lean#L8536), [Dicyclic.OrderChecks.ten_histograms](Solution.lean#L8551)

### OrderChecksRun

[Dicyclic.OrderChecks.mem_cases](Solution.lean#L8590), [Dicyclic.OrderChecks.unique_cases](Solution.lean#L8598), [Dicyclic.OrderChecks.count_cases](Solution.lean#L8610), [Dicyclic.OrderChecks.interval_total](Solution.lean#L8633), [Dicyclic.OrderChecks.first_hundred](Solution.lean#L8641), [Dicyclic.OrderChecks.second_hundred](Solution.lean#L8642), [Dicyclic.OrderChecks.third_hundred](Solution.lean#L8643), [Dicyclic.OrderChecks.fourth_hundred](Solution.lean#L8644), [Dicyclic.OrderChecks.fifth_hundred](Solution.lean#L8645), [Dicyclic.OrderChecks.statistics](Solution.lean#L8647)

### OrderChecksVerified

[Dicyclic.OrderChecks.acceptance](Solution.lean#L8677), [Dicyclic.OrderChecks.universal](Solution.lean#L8690), [Dicyclic.OrderChecks.orders_verified](Solution.lean#L8699)
