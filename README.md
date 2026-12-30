# Small doubling and the rank of a covering progression

[Hexagon 2612.10516](https://hexagonmath.org/2612.10516) · [interactive page](https://onlytheorems.com/paper/covering-rank)

[Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Finite checks](check/check.py) · [Lean audit](lean/Audit.lean)

If a finite nonempty set $A$ in an abelian group satisfies $|A+A|\le K|A|$ with $K\ge2$, how many directions must a box have to cover $A$ by a controlled number of shifts?

The paper gives **rank at most $\lfloor\log_2 K+1\rfloor$**. The box has at most $|A|$ points, and the number of translates is $K^{O((\log\log K)^3)}$ for large $K$. This gives the scale suggested in [Green and Tao, Remark 1.9](https://arxiv.org/abs/math/0511069). In a group with torsion the box may also include a finite subgroup.

More generally let $\kappa=\log_2 K$, $L=2+\kappa$, $0<\varepsilon\le1$ and $j=\lfloor\kappa+\varepsilon\rfloor$. For integers $m\ge1$ and $0\le h\le\kappa$ the rank is at most $j+h$ and the number of translates is at most

$$
(3m)^{j+h}\exp\left(O\left(\kappa\log(L/\varepsilon)\left(1+\log\frac{L}{1+h}\right)^2\right)\right).
$$

The constant is absolute. The parameters, including the subgroup element, remain unique even with all radii multiplied by m. The proof starts from Theorem 4 of [Sums of dilates and the cost of convex covers](https://github.com/macklpgr/dilates-convex-covers), [hexagon:2612.10513](https://hexagonmath.org/2612.10513). Polynomial Freiman–Ruzsa over the integers remains open.

## What Lean proves

**Lean proves Theorem 1 for all the stated parameters.** [covering_rank](lean/Research/Sharp.lean) starts from the cardinality of the actual sumset and gives the generators, finite subgroup, rank, size, cover and translate count. The same declaration includes injectivity for radii enlarged by $m$. The lower-bound examples and the application to dilates remain paper arguments.

The package also gives three direct bounds. The declarations below are in the namespace `Bukh.Rank`. Here $A$ is finite and nonempty in any abelian group. Every output box is symmetric, has at most $|A|$ points and is $m$-proper, including the subgroup coordinate, for any integer $m\ge1$.

- [logarithmic_rank](lean/Research/Starting.lean) assumes just $K\ge2$ and $|A+A|\le K|A|$. With $b=\lfloor10^{32}\kappa\rfloor$ it gives rank at most $b$ and at most $(3m)^b\exp(10^{67}\kappa\log L)$ translates.
- [rank_in_one_box](lean/Research/Rectified.lean) assumes in addition that $A$ lies in one translate of a $2$-proper box $P$ of rank $r$. For $0<\varepsilon\le1$ it gives rank at most $j$ and at most $24(6m)^j4^r|P|/(\varepsilon|A|)$ translates. This count depends on the input box. The more general `rank_of_lift` needs small doubling on an auxiliary parameter set.
- [very_small_doubling](lean/Research/Small.lean) assumes $|A+A|<3|A|/2$ and gives rank at most one with at most $108m$ translates. Strict inequality matters for the subgroup argument. At equality, $\{0,1\}\subset\mathbb Z$ has a difference set that is not a subgroup.

The one-translate proof uses injectivity on doubled parameters. Several translates can introduce carries. Take generators $1,9,81$ and radii one. The 27 translates with centres having digits in $\{1,4,7\}$ tile the interval from 0 to 728. It has 1,457 sums, but its digit vectors have 4,913 sums.

### From the starting cover to sharp rank

[Starting.lean](lean/Research/Starting.lean) imports [Bukh.starting_cover](lean/vendor/ConvexCovers/Starting.lean). The [pinned source snapshot](lean/vendor/README.md) includes only the 87 modules needed from the companion and their licences. The companion uses the [PFR project](https://github.com/teorth/pfr/tree/7d6404b79b11b1a89dd1b6f997a10b14c208c4ed), including an Apache-2.0 adaptation of its weak PFR argument. [Inner.lean](lean/Research/Inner.lean) gives an inner box by a discrete argument. [Normalize.lean](lean/Research/Normalize.lean) handles the final size and properness, even when the original subgroup is too large.

[moving_windows](lean/Research/MovingWindows.lean) proves the estimates of [Cells.lean](lean/Research/Cells.lean) at $C=10^{66}$ and $D=10^{32}$. Page 13 describes the finite proof. The two lists of marked directions use the same positions and weights.

1. [Pieces](lean/Research/Pieces.lean) assigns each retained point to just one piece. [MeshMass](lean/Research/MeshMass.lean) chooses representatives for the cosets and counts the positions of each point and sum. In one coordinate the $L_i$ choices at input give at most $2L_i+2$ at output, allowing the carry and the rounded shift of representatives.
2. [MeshOutput](lean/Research/MeshOutput.lean) absorbs the two extra positions into a small reduction of the output weight. [HighPrefix](lean/Research/HighPrefix.lean) and [MeshExpansion](lean/Research/MeshExpansion.lean) use the same angular marks for every layer.
3. [Active](lean/Research/Active.lean) bounds both the multiplicity at a window and the total over all windows. [AxisPrefix](lean/Research/AxisPrefix.lean) supplies the first list. [StripCount](lean/Research/StripCount.lean) counts contributing pieces for every angular prefix. A common shift for each entire piece gives the second list in [RelationPrefix](lean/Research/RelationPrefix.lean).
4. [AxisCost](lean/Research/AxisCost.lean), [RelationCost](lean/Research/RelationCost.lean) and [WindowBudget](lean/Research/WindowBudget.lean) give a single error allowance. [sharp_rank](lean/Research/Sharp.lean) applies the savings and iteration via [rank_of_moving_windows](lean/Research/Starting.lean).

## Checks

Run from the repository root with Python 3, Tectonic and Lean 4.33.1. The Python checks use only the standard library.

~~~sh
python3 -B check/check.py | diff - check/output.txt
python3 -B check/geometry.py | diff - check/geometry-output.txt
python3 -B check/windows.py | diff - check/windows-output.txt
(cd paper && SOURCE_DATE_EPOCH=1798588800 tectonic main.tex)
cd lean
export LEAN_NUM_THREADS=2
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean | diff - audit-output.txt
lake env leanchecker Research Audit ConvexCovers Projections
LEAN_NUM_THREADS=1 lake env leanchecker --fresh Audit
~~~

The first program covers 163,848 prefix cases through length 11, including tied maximizers. [geometry.py](check/geometry.py) checks 65,792 weighted expansions, 3,120 cyclic subgroup cases, 10,968 radius cutoffs and the digit example. [windows.py](check/windows.py) tests 476,928 output positions on 56 cyclic meshes, with three cosets and a nonadditive choice of representatives.

The package builds with Mathlib v4.33.1. Kernel replay passed for the 60 project modules including Audit and all 87 modules of the starting cover. A separate replay of Audit from an empty environment includes all imports. The [81 axiom reports](lean/audit-output.txt) each list only propext, Classical.choice and Quot.sound. The final declaration takes no geometric or moving-window hypotheses.

## Contributions and use of AI

Mack Grenfell directed the work. GPT-6.3 Astra (Codex) found the arguments, wrote the paper and prepared the original Lean and Python checks. Each core step had an independent AI check by hand derivation. Claude Opus checked the starting cover. Claude Sonnet checked the geometry, savings, iteration and normalization. Codex wrote the revision and extended the Lean proofs and Python checks. Codex supplied the finite mesh argument and completed the formal proof of Theorem 1. Separate Codex agents developed and checked the geometry, incidence counts, prefix estimates and transfer to finite sets.

No person has checked the proofs. The paper has not been peer reviewed.

The code is [MIT licensed](LICENSE). The paper is under [CC BY 4.0](paper/LICENSE).
