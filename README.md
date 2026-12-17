# F₃[T] Chowla · Lean 4.36 proof bridges

This companion to [OurGoldbachProofs/fq-char3-exp-two-point-chowla at 8038551](https://github.com/OurGoldbachProofs/fq-char3-exp-two-point-chowla/tree/8038551b81de37f2c6ced7ef1631b5f7ec20281d) imports the original statements unchanged. It formalizes implications between the project's hypotheses. It does **not** establish the underlying analytic cancellation unconditionally.

## A smaller set of sufficient assumptions

[RetainedBridge.lean](RetainedBridge.lean) proves the following directly against the [upstream types](https://github.com/OurGoldbachProofs/fq-char3-exp-two-point-chowla/blob/8038551b81de37f2c6ced7ef1631b5f7ec20281d/lean/FqChar3ExpChowla/Interfaces.lean).

```lean
theorem six_implies_seven :
    SmallSlopeLiouvilleExpBoundInput → RetainedMatrixCellAndNormInput
theorem task07_implies_task08 (h : Task07Stmt) : Task08Stmt
```

The seven-field bundle is equivalent to its first six fields. The eight-task bundle is equivalent to Tasks 02, 03, 05, 06 and 07 together. These equivalences give sufficient sets, with no claim of minimality. In particular, the mixed μ–λ bound inside field 6 is unused for this implication.

## Reading the proof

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

[CheckBridge](CheckBridge.lean) checks the two function types and prints the axioms of seven declarations. Only `propext`, `Classical.choice`, and `Quot.sound` are allowed. A hypothesis still appears in the type of an implication even when the axiom list is clean.

## 中文摘要

在上游原接口下，已将论文定理 3(c) 的推导写成 Lean 证明。小斜率 Liouville 双相关界可以推出保留矩阵的逐项界、整除障碍与算子范数界。将各层余因子补到相同次数，可以统一控制整行和整列的支撑大小。原七项输入中前六项已足够，社区任务 07 可推出 08。仍缺少解析输入的无条件证明，也没有处理远离对角线的整个矩阵。

Developed with OpenAI Codex. The upstream proof, paper and interfaces belong to their respective contributors.
