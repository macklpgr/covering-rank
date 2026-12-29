# Small doubling and the rank of a covering progression

[Hexagon 2612.10516](https://hexagonmath.org/2612.10516) · [interactive page](https://onlytheorems.com/paper/covering-rank)

[Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Finite checks](check/check.py) · [Lean statements](lean/Audit.lean)

If a finite nonempty set $A$ in an abelian group satisfies $|A+A|\le K|A|$ with $K\ge2$, how many directions must a box have to cover $A$ by a controlled number of shifts?

**Rank at most $\lfloor\log_2 K+1\rfloor$ suffices.** The box has at most $|A|$ points, and the number of translates is $K^{O((\log\log K)^3)}$ for large $K$. This gives the scale suggested in [Green and Tao, Remark 1.9](https://arxiv.org/abs/math/0511069). In a group with torsion the box may also include a finite subgroup.

More generally let $\kappa=\log_2 K$, $L=2+\kappa$, $0<\varepsilon\le1$ and $j=\lfloor\kappa+\varepsilon\rfloor$. For integers $m\ge1$ and $0\le h\le\kappa$ the rank is at most $j+h$ and the number of translates is at most

$$
(3m)^{j+h}\exp\left(O\left(\kappa\log(L/\varepsilon)\left(1+\log\frac{L}{1+h}\right)^2\right)\right).
$$

The constant is absolute. The parameters, including the subgroup element, remain unique even with all radii multiplied by m. The proof starts from Theorem 4 of [Sums of dilates and the cost of convex covers](https://github.com/macklpgr/dilates-convex-covers), [hexagon:2612.10513](https://hexagonmath.org/2612.10513). Polynomial Freiman–Ruzsa over the integers remains open.

## Checks

Run from the repository root with Python 3, Tectonic and Lean 4.33.1. The Python check uses only the standard library.

~~~sh
python3 -B check/check.py | diff - check/output.txt
(cd paper && tectonic main.tex)
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker Research Audit
~~~

The program enumerates every binary mark pattern up to length 11, every admissible positive excess, four rational choices of the step parameter and all tied maximizers. It checks the two prefix estimates on step functions. Every nonnegative nondecreasing cost list is a nonnegative linear combination of those functions.

Lean verifies **only the bookkeeping**. Bukh.Prefix.select, bounded and finish treat prefix choice, accumulated cost and stopping. Bukh.Rank.rank_of_inputs assumes 1 ≤ C and Inputs C. These hypotheses include the starting cover, savings for every prefix with a fixed error below a specified cost cap, and normalization to an m-proper box of size at most |A|. The compression, projection, savings and justification of that error bound remain paper arguments.

This copy built from source with Lean 4.33.1 and the pinned Mathlib packages. Kernel replay passed for all 5 local modules including Audit. The [4 axiom reports](lean/audit-output.txt) list only propext, Classical.choice and Quot.sound.

## Contributions and use of AI

Mack Grenfell directed the work. GPT-6.3 Astra (Codex) found the arguments, drafted and wrote the paper, and prepared the Lean and Python checks. Each core step had one independent AI check by hand derivation. Claude Opus checked the starting cover. Claude Sonnet checked the geometry, savings, iteration and normalization. The geometric lemmas had no numerical tests. Separate checks tested individual window positions and the savings arithmetic.

No person has checked the proofs. The paper has not been peer reviewed.

The code is [MIT licensed](LICENSE). The paper is under [CC BY 4.0](paper/LICENSE).
