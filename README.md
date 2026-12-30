# Small doubling and the rank of a covering progression

[Hexagon 2612.10516, original edition](https://hexagonmath.org/2612.10516v1) · [interactive page](https://onlytheorems.com/paper/covering-rank)

[Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Finite checks](check/check.py) · [Lean audit](lean/Audit.lean)

If a finite nonempty set $A$ in an abelian group satisfies $|A+A|\le K|A|$ with $K\ge2$, how many directions must a box have to cover $A$ by a controlled number of shifts?

The paper gives **rank at most $\lfloor\log_2 K+1\rfloor$**. The box has at most $|A|$ points, and the number of translates is $K^{O((\log\log K)^3)}$ for large $K$. This gives the scale suggested in [Green and Tao, Remark 1.9](https://arxiv.org/abs/math/0511069). In a group with torsion the box may also include a finite subgroup.

More generally let $\kappa=\log_2 K$, $L=2+\kappa$, $0<\varepsilon\le1$ and $j=\lfloor\kappa+\varepsilon\rfloor$. For integers $m\ge1$ and $0\le h\le\kappa$ the rank is at most $j+h$ and the number of translates is at most

$$
(3m)^{j+h}\exp\left(O\left(\kappa\log(L/\varepsilon)\left(1+\log\frac{L}{1+h}\right)^2\right)\right).
$$

The constant is absolute. The parameters, including the subgroup element, remain unique even with all radii multiplied by m. The proof starts from Theorem 4 of [Sums of dilates and the cost of convex covers](https://github.com/macklpgr/dilates-convex-covers), [hexagon:2612.10513](https://hexagonmath.org/2612.10513). Polynomial Freiman–Ruzsa over the integers remains open.

## What Lean proves

**The general sharp rank bound is still conditional in Lean.** The results on page 12 do have complete proofs. The declarations below are in the namespace `Bukh.Rank`. Here $A$ is finite and nonempty in any abelian group. Every output box is symmetric, has at most $|A|$ points and is $m$-proper, including the subgroup coordinate, for any integer $m\ge1$.

- [logarithmic_rank](lean/Research/Starting.lean) assumes just $K\ge2$ and $|A+A|\le K|A|$. With $b=\lfloor10^{32}\kappa\rfloor$ it gives rank at most $b$ and at most $(3m)^b\exp(10^{67}\kappa\log L)$ translates.
- [rank_in_one_box](lean/Research/Rectified.lean) assumes in addition that $A$ lies in one translate of a $2$-proper box $P$ of rank $r$. For $0<\varepsilon\le1$ it gives rank at most $j$ and at most $24(6m)^j4^r|P|/(\varepsilon|A|)$ translates. This count depends on the input box. The more general `rank_of_lift` needs small doubling on an auxiliary parameter set.
- [very_small_doubling](lean/Research/Small.lean) assumes $|A+A|<3|A|/2$ and gives rank at most one with at most $108m$ translates. Strict inequality matters for the subgroup argument. At equality, $\{0,1\}\subset\mathbb Z$ has a difference set that is not a subgroup.

The one-translate proof uses injectivity on doubled parameters. Several translates can introduce carries. Take generators $1,9,81$ and radii one. The 27 translates with centres having digits in $\{1,4,7\}$ tile the interval from 0 to 728. It has 1,457 sums, but its digit vectors have 4,913 sums.

### Where the general proof stops

[Starting.lean](lean/Research/Starting.lean) imports [Bukh.starting_cover](lean/vendor/ConvexCovers/Starting.lean). The [pinned source snapshot](lean/vendor/README.md) includes only the 87 modules needed from the companion and their licences. The companion uses the [PFR project](https://github.com/teorth/pfr/tree/7d6404b79b11b1a89dd1b6f997a10b14c208c4ed), including an Apache-2.0 adaptation of its weak PFR argument. [Inner.lean](lean/Research/Inner.lean) gives an inner box by a discrete argument. [Normalize.lean](lean/Research/Normalize.lean) handles the final size and properness, even when the original subgroup is too large.

[rank_of_moving_windows](lean/Research/Starting.lean) gives the full $h,\varepsilon,m$ statement from **MovingWindows** for one real $C\ge10^{66}$ with $D=10^{32}$. [Cells.lean](lean/Research/Cells.lean) spells out the remaining obligation on every intermediate box above the stopping rank and under the cost cap.

1. Construct weighted position cells with the required incidence counts for retained points and sums. [Expansion](lean/Research/Expansion.lean) proves the exact weighted sumset inequality. [Angular](lean/Research/Angular.lean) handles circular compression on equal grids and gives a criterion for pair expansion. The grid approximations and the high-coordinate bound for actual windows still need proof.
2. Supply the marked fibres and relation clusters for every required prefix. [FibreBound](lean/Research/FibreBound.lean) counts projections given lift and width data. [Dual](lean/Research/Dual.lean), [Flags](lean/Research/Flags.lean) and [Clusters](lean/Research/Clusters.lean) construct the dual basis, projection flags and lower-rank boxes. [TailCover](lean/Research/TailCover.lean) and [Relation](lean/Research/Relation.lean) cover the projected lifts by balls and produce a cluster from common coordinate bounds. The active lifts, their integrated counts and the simultaneous bounds on contributing pieces still need proof.
3. Prove the simultaneous error bound $3\delta+2(\log K+r\log 6)\le C\kappa\log(L/\varepsilon)$. [Savings](lean/Research/Savings.lean) derives both savings from the corresponding mass estimates. [FromWindows](lean/Research/FromWindows.lean) supplies the inputs to the checked iteration.

## Checks

Run from the repository root with Python 3, Tectonic and Lean 4.33.1. The Python checks use only the standard library.

~~~sh
python3 -B check/check.py | diff - check/output.txt
python3 -B check/geometry.py | diff - check/geometry-output.txt
(cd paper && SOURCE_DATE_EPOCH=1798502400 tectonic main.tex)
cd lean
export LEAN_NUM_THREADS=2
lake exe cache get
lake build
lake env lean Audit.lean | diff - audit-output.txt
lake env leanchecker Research Audit ConvexCovers Projections
lake env leanchecker --fresh Audit
~~~

The first program covers 163,848 prefix cases through length 11, including tied maximizers. [geometry.py](check/geometry.py) checks 65,792 weighted expansions, 3,120 cyclic subgroup cases, 10,968 radius cutoffs and the digit example.

The package builds with Mathlib v4.33.1. Kernel replay passed for the 37 project modules including Audit and all 87 modules of the starting cover. A separate replay of Audit from an empty environment includes all imports. The [62 axiom reports](lean/audit-output.txt) each list only propext, Classical.choice and Quot.sound. The printed hypotheses specify which results are conditional.

## Contributions and use of AI

Mack Grenfell directed the work. GPT-6.3 Astra (Codex) found the arguments, wrote the paper and prepared the original Lean and Python checks. Each core step had an independent AI check by hand derivation. Claude Opus checked the starting cover. Claude Sonnet checked the geometry, savings, iteration and normalization. Codex wrote the revision and extended the Lean proofs and Python checks. Separate Codex agents worked on the geometry and reviewed the new bounds.

No person has checked the proofs. The paper has not been peer reviewed.

The code is [MIT licensed](LICENSE). The paper is under [CC BY 4.0](paper/LICENSE).
