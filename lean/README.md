# 弱全染色猜想的渐近形式化

本工程对应 Zhijun Lu、Chengshuo Qiao、Qirui Ying 的 *The Asymptotic Proof of the Weak Total Coloring Conjecture*（FGST edition）。使用 Lean 4.33.1 和随附的标准库。

两个主定理均已在 `mathlib/` 工程中证明。对最大度足够大的有限简单图，定理 1.8 给出 $\Delta+3$ 全染色，定理 1.9 在最大共同邻点数满足 $\Delta_2\le\mu\Delta$ 时给出 $\Delta+2$ 全染色。`WeakTotalColoring.theorem_1_8_and_1_9` 为两条结论给出同一个正整数阈值 $\Delta_0$，并为定理 1.9 给出正实常数 $\mu$。

```console
lake build
lake env lean CheckWeakTotalColoring.lean
```

`mathlib/` 下的独立工程固定 Mathlib v4.33.1，接入公开的 Vizing 边染色证明，从而取得正则图的初始边染色与唯一缺色。在该目录执行 `lake build` 和 `lake env lean CheckWeakTotalColoringMathlib.lean` 可复核边染色、集中界及其应用。仓库固定 Vizing 源码修订 `4802ac1ed552f6e688375205e795681465133826`。[Vizing 定理模块](https://github.com/sneed-and-feed/lean-theorems-2/tree/4802ac1ed552f6e688375205e795681465133826/Formalization/VizingsTheorem)

`Graph` 以对称、无自环的邻接关系和无重复顶点枚举表示有限简单图。`TotalColorable G k` 表示存在一个以 `Fin k` 为调色板的全染色，同时检查相邻顶点、相邻边、边与端点之间的颜色冲突。定理 1.9 的正绝对常数以有理数表示。

| 论文位置 | Lean 结果 | 证明覆盖范围 |
| --- | --- | --- |
| 引理 3.1 | `Graph.exists_regular_extension` | 完整正则扩充和共同邻点数上界。辅助图用三元坐标位移构造。 |
| 引理 3.2 | `Completion.lemma_3_2` | 完整补色准则，包括从无奇环构造冲突边图的二分。 |
| 引理 3.3 | `FiniteProbability.lovasz_local_lemma` | 有限有理概率空间上的条件形式，保留非邻居补事件的条件概率前提。 |
| 引理 3.4–3.7 的概率基础 | `RealFiniteProbability.finite_freedman_of_variance_bound`、`finite_weighted_chernoff`、`finite_mcdiarmid`、`AdaptiveExposure.QueryPlan.statistic_abs_tail` | 有限模型的指数尾界和有界差分界。自适应揭示支持二元询问、命中后揭示、完整揭示及例外事件修正。第 5 节以有限优先级实现随机提议，并显式估计平局和离散化造成的误差。 |
| 第 3 节旧色符号 | `EdgeColoring.unique_missing_color`、`EdgeColoring.unique_neighbor_of_not_missing` | 从已给出的合法边染色证明缺色与指定颜色的邻点具有唯一性。 |
| 引理 4.1 | `Graph.exists_dense_block_decomposition_rational` | 使用有理尺度 $\varepsilon$ 与显式常数，得到两两不交的稠密块、稠密点覆盖、度数和边界估计。 |
| 引理 4.2 | `CoordinateKempeMixing.eventually_dense_block_missing_colors` | 两阶段双色分量交换、稠密块与邻域的缺色计数、外部轻点缺色权重，以及每点至多 $(2+\varepsilon)D$ 条两端缺色相同的边。 |
| 第 5 节的起始构造 | `ColorCut.eventually_balanced_coloring_and_cut`、`VirtualColoring.retainedAt_marginal_error`、`eventually_prefix_colorQuiet_error` | 从初始边染色选出缺色平衡的旧染色和满足辅助比较的随机割。验证提议保留、头点空闲和指定颜色未出现的概率，控制有关联合事件的误差，并用邻点非边取得余量。 |
| 第 6 节的稀疏选项 | `OptionTable.eventually_choose_options`、`OptionTable.WeightedTestFamily.exists_selection_with_thresholds` | 验证实际提议的接受率、条件耦合、两类负载递推和三遍自适应揭示。无权情形从原表的初始负载取得相容选项，并把结果提升回原始列表。加权情形已接通迭代，保留显式的数值条件。 |
| 第 7.1 节的稀疏列表 | `eventually_prefix_neutral_calibrates`、`prefix_load_joint_bounds`、`eventually_prefixStartup_row_tail`、`eventually_prefix_load_tests` | 从稠密块边界构造人工邻接与禁色，校准中性赋值的抽样率，验证实际列表长度和两类负载的期望与集中界。每种初始测试的失败概率均至多为 $D^{-40}$，可与窄列测试联合选取。 |
| 第 7.2 节的窄列选择 | `DenseAssignments.ComplementMatching.exists_block_pairing`、`NarrowCells.Layout.exists_result_with_paper_bounds`、`NarrowCells.Layout.Result.sparseListsOfMargin` | 构造补图匹配、精确计数窄列与可选单点行，并在显式可用格数量条件下同时控制实际稀疏列表损失、轻点足迹与缺色分数。 |
| 第 7.3 节的终端选择 | `OptionTable.exists_terminal_selection`、`OptionTable.SparseLists.finish_score_eq` | 从低负载剩余列表选出相容选择，验证稀疏点覆盖、相容头点和邻接约束，并识别实际边界分数。 |
| 引理 8.1 的熵压缩 | `EntropyReplay.exists_complete_of_dyadic_scores`、`DenseAssignments.exists_dense_unit_assignment` | 按实际有限标记目录对擦除记录编号，验证二项计数和加权分桶。给定状态相关候选列表的大小界，得到所有分数同时达标的完整赋值。 |
| 第 8.2 节的非边对与中等列 | `DenseAssignments.PairLayout.exists_pair_assignment`、`DenseAssignments.ModerateLayout.exists_moderate_assignment` | 给定候选容量与权重界，分别在实际旧色头点上选择非边对与中等列。每阶段保持已有选择相容，并控制轻点足迹与缺色分数。 |
| 第 8.3 节的中性赋值 | `NeutralSelection.eligibleRows_card_loss`、`NeutralSelection.eventually_neutral_block_choice`、`NeutralSelection.residual_matrix_head_slack` | 证明可选行数的损失界，在所有块同时采样中性赋值，检查物理删行、删列后的平衡、度数损失与头符号余量。 |
| 第 8.4 节 | `NeutralSelection.BlockData.eventually_cut_input`、`DenseAssignments.eventually_totalColorable_of_scaled_residual_blocks` | 用旧色和实际顶点构造剩余矩阵，验证固定割、平衡、度数、共同邻点数和数值余量。每个状态按实际外部冲突删格，用 Lean 已证明的彩虹完美匹配族及熵压缩选出相容块染色，并调用第 9 节补色。 |
| 第 8.4 节的匹配证明 | `Rainbow.PaletteSampling.eventually_exists_complete_family`、`Rainbow.BlockReplay.eventually_pruned_assignment_supply` | 将割的两侧矩阵编码为四元超图，取得多组近完美彩虹匹配，再沿交替路用备用色补齐。在熵压缩所需的剪枝限制下，证明所需数量的彼此边不交的彩虹完美匹配。 |
| 第 9 节 | `SparseDense.colorable_of_sparse_dense_cuts` | 将稀疏割与各稠密块的割拼接成冲突边图的一次二分，再补全全染色。 |
| 引理 10.1 | `StarSelection.totalColorable` | 从合法的星形操作族推导全部边与顶点的同步重着色。 |
| 第 10 节的旧边染色 | `PaletteGroups.exists_balanced_grouped_coloring`、`old_coloring_of_grouped_missing` | 从初始边染色分组并验证群组共同邻点数、同组邻点数和有序叶对界。再执行两轮二进制配对及中间的调色板换色，得到三项旧边染色估计。 |
| 第 10 节的分段与占用 | `MissingColorStats.exists_weighted_stars_of_arc_weights`、`StarSegmentation.component_arc_weight_bounds` | 由旧染色弧权得到独立抽弧、备用色删弧、路径和环分段及实际加权星形操作。验证单弧权重保留、逐位置占用和共享资源的余量。 |
| 第 11 节的候选抽样 | `WeightedStars.eventually_totalColorable_of_weightedStars` | 从加权星形操作构造候选超图，验证精确保留概率、条件期望、目标行和共享行联合集中，调用第 13 节的匹配结论。 |
| 引理 12.1 | `ReserveTargetTests.slot_test_multiplicity_le`、`ReserveEligibility.totalColorable_from_tested_main` | 验证匹配的目标测试行及其重数，构造剩余点的合法备用操作，应用局部引理并得到全染色。 |
| 引理 13.1 使用的线性 Talagrand 界 | `Talagrand.finite_linear_talagrand`、`Talagrand.finite_linear_talagrand_difference` | 对有限独立试验，验证带例外事件的可观察统计量和带符号和的尾界，保留 Delcourt–Postle 材料的常数。 |
| 引理 13.1 的预处理 | `DegreeCompletion.completed_degree`、`CleanupSampling.conditional_marked_mass_le`、`CleanupSampling.markedCount_high_tail`、`ConflictCleanup.exists_cleanup_row_bounds` | 验证超图补全、六条删除规则的取样界和正证书、被标记项总数的尾界，以及从各行的失败概率到同时满足测试的局部引理。 |
| 引理 13.1 的匹配结论 | `CleanupSampling.exists_conflictFree_matching_with_small_uncovered` | 对任意正的允许漏覆盖比例，选择正度数窗口及共同邻点数常数。验证原宿主到两次补齐、抽样清理、有理数种子多轮匹配及投影的完整过程，得到每个测试的漏覆盖上界。论文中指定的数值常数仍需单独比较。 |
| 定理 1.8 | `Theorem18`、`theorem_1_8` | 完整无条件证明，从原图的正则扩充、旧边染色与随机割出发，经过实际稀疏列表、稠密块相容染色及最终补色。 |
| 定理 1.9 | `Theorem19`、`theorem_1_9` | 完整无条件证明，含原图的保共同邻点正则扩充、初始边染色、组内交换、加权星形操作、候选匹配和全染色。 |
| 两个主定理的共同阈值 | `theorem_1_8_and_1_9` | 取两条结论度数阈值的最大值，将正有理常数 $\mu$ 提升为实数。 |

第 8.4 节的 Lean 证明在本文所需的矩阵参数下构造彩虹完美匹配族。它先用第 13 节的有限超图匹配得到近完美匹配，再用备用色补齐，并在移除已有匹配的边后重复。论文在同一处引用 MPS 推论 8.12。[MPS 推论 8.12](https://arxiv.org/pdf/1805.07564v3#page=32)

两个 `Check` 文件列出关键结果的公理依赖。`mathlib/CheckWeakTotalColoringMathlib.lean` 检查两个主定理及其共同阈值结论，三条结果的公理依赖均为 `propext`、`Classical.choice` 和 `Quot.sound`。
