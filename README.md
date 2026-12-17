# F₃[T] Chowla · Lean 4.36 proof bridges

This companion to [OurGoldbachProofs/fq-char3-exp-two-point-chowla at 8038551](https://github.com/OurGoldbachProofs/fq-char3-exp-two-point-chowla/tree/8038551b81de37f2c6ced7ef1631b5f7ec20281d) imports the original statements unchanged. It formalizes implications between the project's hypotheses. It does **not** establish the underlying analytic cancellation unconditionally.

## Main result · four analytic inputs, three community tasks

[ProgressionBridge.lean](ProgressionBridge.lean) proves two equivalences using the **existing** upstream definitions. All source and checker files are in this directory.

```lean
theorem first_four_iff :
    AnalyticCoreInputs ↔ FixedProgressionPelletBoundInput ∧ NondegenerateLinWanTorusInput ∧
      Macroscopic18deBilinearBoundInput ∧ FourTermSelbergSieveBoundInput

theorem three_tasks_iff :
    CommunityHarvestBundle ↔ Task02Stmt ∧ Task03Stmt ∧ Task05Stmt
```

| Starting hypothesis | Derived statements |
| --- | --- |
| Input 1, the fixed progression estimate | Input 5 (μ–μ), input 6 (λ–λ and μ–λ), input 7 (retained entries and operator bound) |
| Task 02 | Tasks 06, 07 and 08 |
| Tasks 02, 03, 05 | The upstream eight-task bundle and its seven-field analytic core |

**What is still missing?** The fixed progression estimate, the nondegenerate torus bound, the macroscopic estimate and the four-term sieve bound remain hypotheses. The upstream proofs of Tasks 01 and 04 and the upstream assembly lemmas are reused. The reduction concerns the formal statements and does not assert minimality. It leaves the full off-diagonal matrix open.

## Unconditional torus results

[Exact formulas, proof links and finite checks](torus/README.md) cover every multiplicative shift of the two-dimensional torus sum. The resulting dilation operator has sharp norm q^(3/2) for q > 3. This controls weighted averages. The pointwise bound 4q is proved for q ≤ 18 and remains a hypothesis for larger fields. An independent enumeration at q = 3¹² gives |T|/q = 3.9945149132… . See [BridgeAll](BridgeAll.lean) for the reduced core with one normalized coefficient and both denominator orientations covered.

## Corollary 4.1 without the coprimality indicator

The [statement](Pointwise.lean) and [literal target check](CheckUntrimmed.lean) include both signs, every admissible nonzero shift, every finite realization of the monic box and every unitary additive twist. Two independent sets of sufficient hypotheses work.

```lean
theorem untrimmed_from_one : FixedProgressionPelletBoundInput → Untrimmed
theorem untrimmed_from_three : Macroscopic18deBilinearBoundInput → Untrimmed
```

Input 1 gives the result by specializing the small-slope estimate. For input 3 alone, [Pointwise](Pointwise.lean) first takes d = e = 0 and η = 1/2, retaining coprimality. [Partition](Partition.lean) partitions the sum by the monic gcd g of f and h. A nonzero term requires g squarefree. Write f = gy and h = gk. In the smaller box the twist pulls back along multiplication by g, up to a constant phase. Two additional coprimality masks suffice to reconstruct the Möbius factors.

[LayerEstimate](LayerEstimate.lean) bounds a layer of degree i both by 3^(n−i) and, for i < n, by B · 3^(2i + (n−i)(1−δ)). Taking s = min(1/4,δ/8) yields (B+1) · 3^((1−s)n) for every layer. [DivisorMass](DivisorMass.lean) bounds the number of squarefree divisors by K · 3^(sn/2) uniformly in h, using a fixed degree cutoff on its distinct irreducible factors. [Untrimmed](Untrimmed.lean) combines the two bounds. The resulting normalized exponent is s/2. Degree i = n is covered by the counting bound and never invokes an estimate at degree zero.

### How a fixed progression controls general small slopes

Specialize input 1 at η = 1/2 with constants B,c. Put s = min(1/128,c/4). The resulting μ–μ estimate has slope s, saving s and the same B.

1. [Static](Static.lean) and [ProgressionBridge](ProgressionBridge.lean) separate the monic common factor of each row's slope and intercept. The identity μ(gy) = μ(g)μ(y)·1_{(g,y)=1} holds even when a factor is not squarefree. Restore the coprime condition by summing over good residues. Each restriction is a projection with no loss for estimates uniform over additive characters. The two restorations together cost at most 3^(2sN).
2. For the primitive rows, [Primitive](Primitive.lean) writes a = Mt and c = σDt with D,M coprime monics and σ in {1,−1}. The determinant divided by t is nonzero and coprime to DM. The transformed intercepts absorb the change of center.
3. [Center](Center.lean) uses Y = T^(N+deg t) + t(X−Tᴺ). Its image is exactly one residue class in the larger monic box. The proof explicitly extends the old additive twist, checks the new leading terms on the whole box and projects back to the image.
4. [Fixed](Fixed.lean) applies the original fixed estimate with n = N + deg t + deg D + deg M. The enlarged box costs at most 3^(sN). The total loss 3^(3sN) leaves at least sN in the saving. No extra small-slope analytic input is used.

The following intermediate results explain how the reduction is assembled.

## The two small-slope estimates are equivalent

[ReverseBridge.lean](ReverseBridge.lean) proves the converse as well. At this intermediate step the first five fields suffice. The fixed-progression step above then eliminates the fifth.

```lean
theorem five_iff_six : SmallSlopeMoebiusExpBoundInput ↔ SmallSlopeLiouvilleExpBoundInput
theorem task06_iff_task07 : Task06Stmt ↔ Task07Stmt
theorem task06_implies_task08 : Task06Stmt → Task08Stmt
```

The equivalence concerns existential constants. It does not preserve a prescribed slope or exponent.

### From Möbius to Liouville

[Decompose](Decompose.lean) proves the polynomial square-divisor identity. Each monic y has a unique representation p²z with monic p and monic squarefree z. Only that term survives in the sum of μ(y/p²) over monic p with p² ∣ y. Its sign is λ(y). This is a polynomial version of a step in the upstream paper, distinct from the upstream theorem over the natural numbers.

[Residues](Residues.lean) and [LiftRow](LiftRow.lean) partition X = u + qY over **all** residues modulo q = p² for the small moduli. For each surviving residue, q divides cu+d. The new slopes are aq and c. The determinant is unchanged since

```text
(aq)((cu+d)/q) − c(au+b) = ad − cb.
```

There are 3^deg(q) residues. This factor cancels the loss of box size in the normalization. We can apply the small-slope estimate directly, with no common-factor assumptions. [LiftBudget](LiftBudget.lean) chooses ρ = min(1/16, ε/32, δ/16) for both the new slope and the new exponent. For deg p ≤ 4ρN the shorter box still has degree at least N/2. Larger p are handled by counting monic quotients. The same summable majorant as below gives the constant (B+1)/(1−3^(−1/2)). Two applications give the pure λ–λ estimate.

## The squarefree direction

[SieveBridge.lean](SieveBridge.lean) proves that the **original seven-field bundle is equivalent to fields 1–4 plus a pure Liouville–Liouville estimate**. In particular, the mixed estimate can be dropped from field 6. The [community tasks](https://github.com/OurGoldbachProofs/fq-char3-exp-two-point-chowla/blob/8038551b81de37f2c6ced7ef1631b5f7ec20281d/lean/FqChar3ExpChowla/Community/HarvestStatements.lean) reduce to **02, 03, 05 and 07**. No minimality claim is intended.

| Checked declaration | Conclusion |
| --- | --- |
| `six_iff_pure` | The pure λ–λ estimate suffices for field 6, including μ–λ. |
| `six_implies_five` | The mixed estimate in field 6 yields field 5 (μ–μ). |
| `six_implies_seven` | The λ–λ estimate in field 6 yields the retained matrix estimate. |
| `four_tasks_iff` | Tasks 02, 03, 05, 07 together are equivalent to the upstream eight-task bundle. |
| `five_inputs_iff` | Fields 1–4 plus `PureLiouville` are equivalent to `AnalyticCoreInputs`. |

### The squarefree restriction argument

Each application of the sieve replaces a Liouville weight by a Möbius weight. A uniform additive twist estimate is essential to this argument.

* [Projection](Projection.lean) projects onto q ∣ cX+d by averaging twists over the additive dual of F₃[T]/(q). It works for every nonzero modulus, even with repeated factors. The constant term and the centering at Tᴺ contribute a unit complex phase.
* [SquareFilter](SquareFilter.lean) uses the union of the normalized prime factors of the finitely many values of cX+d. Inclusion–exclusion gives the squarefree indicator as a signed sum of square-divisibility conditions. Unique factorization recovers the indexing subset from its monic product.
* [CountSquares](CountSquares.lean) counts values divisible by p² by injecting them into the box of monic quotients. For m = deg p and e = deg c the **unnormalized** twisted sum is bounded both by B · 3^((1−δ)N) and by 3^(N+e−2m), including empty fibers. No coprimality of c and p is required.
* [Decay](Decay.lean) takes e ≤ δN/16. Splitting at m = δN/4 gives the common majorant (B+1) · 3^((1−δ/16)N) · 3^(−3m/2). There are at most 3^m products at level m. The geometric mass is at most 1/(1−3^(−1/2)).
* [Twisted](Twisted.lean) gives the new slope min(ε,δ/16), exponent δ/16 and constant (B+1)/(1−3^(−1/2)). Apply the restriction twice, swapping the two rows in between, to pass from λ–λ to μ–μ. The formalization permits the original existential constants to change.

This direction λ → μ is independent of the reverse transfer.

## Retained matrix step

[RetainedBridge.lean](RetainedBridge.lean) proves the following directly against the [upstream types](https://github.com/OurGoldbachProofs/fq-char3-exp-two-point-chowla/blob/8038551b81de37f2c6ced7ef1631b5f7ec20281d/lean/FqChar3ExpChowla/Interfaces.lean).

```lean
theorem six_implies_seven :
    SmallSlopeLiouvilleExpBoundInput → RetainedMatrixCellAndNormInput
theorem task07_implies_task08 (h : Task07Stmt) : Task08Stmt
```

The mixed μ–λ bound inside field 6 is unused for the matrix implication.

### Reading the matrix proof

1. For a fixed degree pair n > k put ℓ = n − k and i = k − deg gcd(r,s). Work on the retained window i ≤ ηℓ. A common divisor failing to divide h makes the fiber empty.
2. [Cells](Cells.lean) starts with any point of a nonempty fiber. Write r = ga and s = gb. Reduce the point modulo L = rb = sa to get a common residue u. The map x ↦ u + Lx identifies the entire fiber with monic polynomials of degree N = ℓ − i. Both quotient forms are monic on this box. Their determinant times g equals h. This covers both translation and reflection.
3. [Transfer](Transfer.lean) separates a phase of modulus one. The remaining additive character is x ↦ ψ(Lx). Dividing by 3ᴺ gives the uniform probability measure. Removing that normalization bounds the entry by B · 3^((1−δ)N), where δ = min(δ₀,1).
4. [Boxes](Boxes.lean) counts the union of all retained levels at once. Set t = ⌊ηℓ⌋ and pad a and b by multiplying both by T^(t−i). The pair (p,q) of degree-t monics determines s via sp = rq for fixed r. Thus at most 3^(2t) columns occur, and the same holds for rows. No distinctness across different encodings is required.
5. [Sparse](Sparse.lean) reindexes the upstream complex Schur test. [Budget](Budget.lean) takes any η > 0 with η(1+ε) ≤ ε. The row and column bound becomes B · 3^((1−δ+2η)ℓ). Choosing η = min(ε/(1+ε), δ/4) saves at least δ/2 in the operator exponent, with the original constant B. This choice can narrow the window. The discarded off-diagonal range is outside this theorem.

The algebra follows Theorem 3(c) of the [upstream paper](https://github.com/OurGoldbachProofs/fq-char3-exp-two-point-chowla/blob/8038551b81de37f2c6ced7ef1631b5f7ec20281d/paper/main.tex). The contribution here is a checked implication, including a fixed-degree encoding, and explicit assembly for the existing community interface. The claims of [audit 1](https://github.com/OurGoldbachProofs/fq-char3-exp-two-point-chowla/issues/1) and [audit 2](https://github.com/OurGoldbachProofs/fq-char3-exp-two-point-chowla/issues/2) concern the upstream revision alone.

## Reproduce

With Python 3.10+, Git, elan and Lean 4.36.0, run from the directory containing both checkouts. Substitute your Python executable as needed.

```sh
git clone https://github.com/ambersigh7/fq-char3-lean-bridges.git
git clone https://github.com/OurGoldbachProofs/fq-char3-exp-two-point-chowla.git upstream
cd upstream
git checkout --detach 8038551b81de37f2c6ced7ef1631b5f7ec20281d
lake exe cache get
python3 -B ../fq-char3-lean-bridges/verify.py
```

Use `--fresh` to additionally replay the bridge and all its imports through Lean's kernel in an empty environment. Allow extra time and memory. The script checks dependency revisions and compiles the 12 upstream modules and the proof extension in a new build directory. It compares the exact upstream verifier output with the supplied log, then optionally performs the replay. A matching Mathlib checkout can be reused with `--deps-from /path/to/project`.

[CheckBridge](CheckBridge.lean), [CheckSieve](CheckSieve.lean), [CheckReverse](CheckReverse.lean) [CheckProgression](CheckProgression.lean) [CheckUntrimmed](CheckUntrimmed.lean) and [CheckOrbit](CheckOrbit.lean) check the implications and print the axioms of 97 declarations. Only `propext`, `Classical.choice`, and `Quot.sound` are allowed. A hypothesis still appears in the type of an implication even when the axiom list is clean.

## 中文摘要

**最终归约为前四项输入，或社区任务 02、03、05。** 已证明固定等差类估计可以单独推出第 5、6、7 项。其余四项解析估计仍是前提。另有两条独立的条件推导，只需第 1 项或第 3 项，就能得到论文推论 4.1 中去除互素限制的完整两点相关界。

在上游原接口下，已将论文定理 3(c) 的推导写成 Lean 证明。小斜率 Liouville 双相关界可以推出保留矩阵的逐项界、整除障碍与算子范数界。将各层余因子补到相同次数，可以统一控制整行和整列的支撑大小。再通过有限傅里叶投影和多项式平方自由筛，可以从纯 Liouville 双相关界推出混合与 Möbius 双相关界。原七项输入只需前四项和纯 Liouville 估计，社区任务 07 可推出 06、08。反向通过多项式平方因子分解和全余数类分拆，已证明 06 与 07 等价。允许更换斜率与指数常数。仍缺少解析输入的无条件证明，也没有处理远离对角线的整个矩阵。

Developed with OpenAI Codex. The upstream proof, paper and interfaces belong to their respective contributors.
