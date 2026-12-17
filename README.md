# F₃[T] Chowla · Lean 4.36 proof bridges

This companion to [OurGoldbachProofs/fq-char3-exp-two-point-chowla at 8038551](https://github.com/OurGoldbachProofs/fq-char3-exp-two-point-chowla/tree/8038551b81de37f2c6ced7ef1631b5f7ec20281d) imports the original statements unchanged. It formalizes implications between the project's hypotheses. It does **not** establish the underlying analytic cancellation unconditionally.

## Main result · five sufficient inputs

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

This route uses the direction λ → μ. It does not assume the paper's reverse transfer μ → λ.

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

[CheckBridge](CheckBridge.lean) and [CheckSieve](CheckSieve.lean) check the original implications and print the axioms of 18 declarations. Only `propext`, `Classical.choice`, and `Quot.sound` are allowed. A hypothesis still appears in the type of an implication even when the axiom list is clean.

## 中文摘要

在上游原接口下，已将论文定理 3(c) 的推导写成 Lean 证明。小斜率 Liouville 双相关界可以推出保留矩阵的逐项界、整除障碍与算子范数界。将各层余因子补到相同次数，可以统一控制整行和整列的支撑大小。再通过有限傅里叶投影和多项式平方自由筛，可以从纯 Liouville 双相关界推出混合与 Möbius 双相关界。原七项输入只需前四项和纯 Liouville 估计，社区任务 07 可推出 06、08。仍缺少解析输入的无条件证明，也没有处理远离对角线的整个矩阵。

Developed with OpenAI Codex. The upstream proof, paper and interfaces belong to their respective contributors.
