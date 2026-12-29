# The Seven-Digit Rigidity Theorem: Unique Recovery of the Plastic and Quartic Constants from Shared Information

**Stephanie Alexander**

*Pisot Dimensional Theory (PDT) and Arithmetic Tensor Geometry (ATG)*

## Why This Result Matters

**Can a single count identify two unknown real numbers?** For the two bases studied in [Pisot Dimensional Theory (PDT)](https://github.com/stalex444/pdt-arithmetic-geometry), seven binary digits suffice.

Two observers receive readings of the same seven-bit word. One sees its value in base $a$, the other in base $b$, with $a,b>1$ real. They agree on a rule beforehand and then work without communicating. For each of the 128 possible words, their labels must agree. How many distinct labels can they use across all the words?

Call the largest possible number of labels $K_7(a,b)$. Starting with the plastic constant $\rho$ and quartic root $Q$ gives 23. **The calculation also works backwards.** Knowing only that the maximum is 23 determines both bases, up to exchange.

$$K_7(a,b)=23 \quad\Longleftrightarrow\quad \{a,b\}=\{\rho,Q\}.$$

The plastic constant $\rho \approx 1.324718$ solves $\rho^3=\rho+1$. The quartic root $Q \approx 1.220744$ solves $Q^4=Q+1$. Each is the unique root above one of its equation. The proof starts with **all real bases greater than one**, including equal bases and transcendental numbers. It derives the short list of candidates.

This gives a precise connection to [Arithmetic Tensor Geometry (ATG)](https://mathcommunity.github.io/oai-math-revised/papers/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=2). The 23 labels give a shared index with 23 possible values. At a fixed distance $L>0$, the ATG weight $L\log_2 23$ of the full index identifies the same pair of bases.

[Worked example](#how-three-words-get-one-label) · [Why seven digits](#why-seven-is-sharp) · [The arithmetic of 23](#where-23-appears-in-the-arithmetic) · [Proof](#proof-of-the-inverse-theorem) · [Lean statements](Challenge.lean)

## How three words get one label

In base $x$, read the rightmost bit as the units digit. Each step to the left multiplies its place value by $x$. Consider three of the 128 possible words.

| Seven-bit word | Value in base $x$ | What forces agreement |
|---|---|---|
| `0001000` | $x^3$ | At $\rho$, this equals the middle reading. |
| `0000011` | $x+1$ | This word participates in both equalities. |
| `0010000` | $x^4$ | At $Q$, this equals the middle reading. |

The first observer sees the same number for the first two words because $\rho^3=\rho+1$. The second sees the same number for the last two because $Q^4=Q+1$. **Both observers can distinguish the first word from the last.** Even so, agreement on the middle word forces them to give all three the same label.

Apply that rule to every pair of words. Whenever either observer sees equal values, join the words. Follow the links as far as they go. Each connected group must have a single label, and giving each group its own label works because either observer can identify the group from the reading alone.

| What we count at seven digits | Number |
|---|---:|
| Possible binary words | 128 |
| Distinct readings in base $\rho$ | 59 |
| Distinct readings in base $Q$ | 82 |
| **Distinct labels recoverable by both observers** | **23** |

The [table reader](tools/read_tables.py) shows how those 23 classes divide the 128 words.

| Words per class | Number of classes | Words accounted for |
|---:|---:|---:|
| 1 | 20 | 20 |
| 2 | 2 | 4 |
| 104 | 1 | 104 |
| **Total** | **23** | **128** |

The three example words all belong to the 104-word class. A word such as `0000000` stands alone. This uneven distribution illustrates why a count of labels and the entropy of a label answer different questions. Entropy also depends on how often each label occurs.

**The pattern of equal readings matters.** Replace $Q$ by the root above one of $x^4=x^3+1$. The observers still see 59 and 82 distinct readings, but now the maximum common count is **19**. The difference lies in which words each observer can tell apart.

## Why seven is sharp

A second comparison shows why the seventh digit matters. Let $s>1$ satisfy $s^4=s^2+1$, so $s$ is the positive square root of the golden ratio.

| Bases / number of digits | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $\rho,Q$ | 1 | 2 | 4 | 8 | 14 | 20 | 23 | **23** |
| $\rho,s$ | 1 | 2 | 4 | 8 | 14 | 20 | 23 | **19** |

Even knowing the entire sequence through six digits leaves at least these two possibilities. At seven digits, the count 23 alone eliminates every rival. **Seven is sharp for the counts.** The partitions themselves already differ at five digits. For instance, words 3 and 16 belong to the same class for $\rho,Q$ and to different classes for $\rho,s$, although both partitions have 20 classes.

The proof also classifies **every attainable seven-digit count at most 23**. The complete list is $11,13,15,16,19,23$. Each occurs, so the minimum is 11. The distinctive feature of 23 is that it identifies the PDT pair and also occurs in the arithmetic of both defining polynomials.

## Where 23 appears in the arithmetic

Write $f(X)=X^3-X-1$ and $g(X)=X^4-X-1$. The [PDT gravity calculation](https://github.com/stalex444/dimensional-origin-Newton/blob/main/gravity_correction.py) uses the screening factor $S(Q)$, where $S(z)=(2z-1)/z^2$. The magnitude 23 appears in three calculations.

| Quantity | How it is obtained | Exact value |
|---|---|---:|
| Common record count | Count the connected groups of seven-bit words. | $23$ |
| Cubic discriminant | Substitute the coefficients of $f$ into the discriminant formula. | $-23$ |
| Algebraic norm of the quartic screening factor | Multiply $S(z)$ over the four roots of $g$. | $-23$ |

One change of word makes the link explicit. Start with `010010` (18), shift left one place and append a 1 to get `100101` (37). If $P_w(x)$ is the value of word $w$ in base $x$, multiply the difference of the two readings by $x$ to follow the PDT convention.

$$D_x=x\big(P_{37}(x)-P_{18}(x)\big)=x(x^5-x^4+x^2-x+1).$$

At the cubic root, the change gives the derivative used in the discriminant calculation and a direct expression for the count.

$$\rho D_\rho=f'(\rho)=3\rho^2-1,\qquad D_\rho^2(D_\rho-1)=K_7(\rho,Q)=23.$$

At the quartic root, the same change gives the screening factor.

$$\frac{D_Q}{Q^4}=\frac{2Q-1}{Q^2}=1-\left(1-\frac1Q\right)^2.$$

The two words here have **six** digits. The **seventh** digit enters the inverse theorem, where it makes the common count decisive. The [arithmetic proof](#checking-the-arithmetic-identities) explains the signs, the norm calculation and the limits of reducing the words modulo 23.

## How PDT and ATG meet

The count has an established information-theoretic meaning. Let $U=P_w(a)$ and $V=P_w(b)$ as $w$ ranges over all 128 words. [Nair's Definition 3.3 and Corollary 3.1](https://arxiv.org/pdf/1112.3471#page=5) connect pairs of readings through steps that keep either coordinate fixed. This is exactly the rule for joining words here. Repeated pairs of readings give the same point, and each step between points lifts to a link between words. Nair's **maximin information** is therefore $I_{\ast}(U,V)=\log_2 K_7(a,b)$ bits, with no probabilities required.

Place the observers at two sites a fixed distance $L>0$ apart. Give each common class a basis label $e_j$ at both sites. With $d=K_7(a,b)$, the two-site diagonal tensor represents the complete shared label. The [ATG definition of a shared index](https://mathcommunity.github.io/oai-math-revised/papers/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=2) gives

$$D(d)=\sum_{j=1}^{d} e_j\otimes e_j,\qquad w(D(d))=L\log_2 d=L\,I_{\ast}(U,V).$$

The logarithm is strictly increasing. For the full common label, the inverse theorem therefore has an equivalent expression in terms of weight.

$$w(D(K_7(a,b)))=L\log_2 23\quad\Longleftrightarrow\quad\{a,b\}=\{\rho,Q\}.$$

**Why use the full label?** If both bases are 2, each observer can identify all 128 words. They could agree to group them into 23 labels, or into any smaller number. Only the maximum captures every distinction the two readings can preserve in common.

Lean proves the class count and its converse. The interpretations in terms of maximin information and ATG weight are outside the eight formal statements. The weight formula assumes a fixed distance and represents the full label as one shared index. The theorem leaves open which representation a physical interaction implements.

## Formal definition

For $0\le n\le7$ and $0\le w<2^n$, let $w_i$ be bit $i$ of $w$, counting from the right. Pad shorter words with leading zeroes and set

$$P_w(x)=\sum_{i=0}^{n-1} w_i x^i.$$

Join $u$ and $v$ if $P_u(a)=P_v(a)$ or $P_u(b)=P_v(b)$. Then $K_n(a,b)$ is the number of connected components. In Lean this is `Seven.common (2^n) a b`. The quotient lives on natural numbers, but all links have endpoints in the allowed range and only the image of that range is counted.

Equivalently, use the bipartite graph with the first observer's readings on one side and the second observer's readings on the other. Each word is an edge. The word classes are exactly the groups of edges in the connected components of this graph, even with repeated edges. For any distribution with full support, $K_n$ is the support size of the maximal deterministic common function. The count itself needs no probability model.

## Proof of the inverse theorem

### 1. Reduce a two-base problem to two one-base bounds

Let $A$ and $B$ be the numbers of distinct readings of the two observers on $m$ words, and let $K$ count their common classes. Grow the visited set by adding a word that shares a reading with an already visited word whenever possible. That step adds at most one new reading across both observers. When there is no such word, the visited set is a union of whole components, and the next word starts a fresh component. That step adds at most two readings. Thus

$$A+B\le m+K.$$

The proof in [Basic.lean](Basic.lean) works for the finite quotient directly. In particular, if $m=128$ and $K\le23$, then $A+B\le151$.

### 2. Cover the continuum of possible bases

[Bounds.lean](Bounds.lean) proves that for every real $x>1$, either there are at least 98 distinct readings, or $x$ is one of the following eight roots with the displayed equality partition. [Roots.lean](Roots.lean) supplies existence and strict increase above one. The numbers in the last column are exact.

| Index | Polynomial | Readings |
|---|---|---:|
| 0 | $X^2-X-1$ | 54 |
| 1 | $X^3-X-1$ | 59 |
| 2 | $X^3-X^2-1$ | 65 |
| 3 | $X^4-X-1$ | 82 |
| 4 | $X^4-X^3-1$ | 82 |
| 5 | $X^4-X^2-1$ | 84 |
| 6 | $X^3-X^2-X-1$ | 96 |
| 7 | $X^5-X-1$ | 96 |

Here is how to check the coverage without locating every possible tie.

* [Bern.lean](Bern.lean) parametrises an open interval by $x=(a+by)/(c+dy)$ with $y>0$ and positive denominator. For each word, multiplying its reading by $(c+dy)^6$ gives a polynomial in $y$. Coefficientwise comparison, strict in degree six, proves strict order throughout the interval.
* [Ordinary.lean](Ordinary.lean) gives chains of 98 strictly increasing readings on 16 bounded intervals and one unbounded interval. The tests only need to establish a lower bound. Extra coincidences elsewhere in the word set are harmless.
* The eight files Zone0.lean through Zone7.lean handle small open intervals around the listed roots. On each side of a root, some adjacent gaps factor as a signed defining polynomial times a positive polynomial. Positivity follows by expanding in the positive distance from a rational lower endpoint. [Chains.lean](Chains.lean) proves that the base-four codes for signed differences preserve every digit difference, so these gap proofs can be reused.
* At a root, a shorter increasing chain gives a lower bound $d$. Every word has the same reading as the representative of its assigned label, and all labels are below $d$. There are therefore exactly $d$ readings and agreement of labels is equivalent to equality of readings. The finite certificates use no approximate comparisons.
* Rational endpoints overlap. The successive comparisons in the coverage proof include all boundary points. For example the open interval around the cubic root runs from 13246/10000 to 13249/10000. Its neighbours end at 13247/10000 and start at 13248/10000 respectively.

Every base has at least 54 readings. A base with 98 or more cannot occur in a pair with $K\le23$, since $98+54>151$. This is the step that excludes every remaining real parameter.

### 3. Match upper and lower certificates

Only 17 unordered pairs from the table satisfy $A+B\le151$, allowing a repeated base. For each pair [Pairs.lean](Pairs.lean) supplies two certificates, checked by [Tables.lean](Tables.lean).

* For the lower bound, maps from the two individual label sets agree on every word, and witnesses hit all $k$ common labels. Distinct common labels cannot be connected.
* For the upper bound, each non-root has a parent with an equal reading in at least one base and strictly smaller integer rank. Following the parent links always leads to a root in a list of size $k$. This leaves at most $k$ components.

| First index | Eligible second indices | Counts in the same order |
|---|---|---|
| 0 | 0, 1, 2, 3, 4, 5, 6, 7 | 54, 11, 13, 19, 19, 16, 25, 26 |
| 1 | 1, 2, 3, 4, 5 | 59, 15, **23**, 19, 19 |
| 2 | 2, 3, 4, 5 | 65, 31, 25, 27 |

Only indices 1 and 3 give 23. These are the roots of $X^3-X-1$ and $X^4-X-1$. The table also explains the example with 59 and 82 readings. Replacing index 3 by index 4 changes the count from 23 to 19.

## Checking the arithmetic identities

For the monic cubic $X^3+pX+q$, the discriminant is $-4p^3-27q^2$. Taking $p=q=-1$ gives $4-27=-23$. For the quartic, Lean checks the resultants of the numerator and denominator of $S$ separately.

$$\operatorname{disc}(f)=-K_7(\rho,Q)=-23,\qquad \operatorname{Res}(g,2X-1)=-23,\qquad \operatorname{Res}(g,X^2)=1.$$

For a monic polynomial, the resultant against a second polynomial is the product of the latter over the roots, counted with multiplicity. The numerator gives $16g(1/2)=-23$. The denominator gives $g(0)^2=1$. Their quotient is the product of $S(z)$ over all four quartic roots. To interpret this product as a field norm, observe that modulo two, $X^4+X+1$ has no linear factor and is not divisible by $X^2+X+1$, the only monic irreducible quadratic over that field. This proves irreducibility over the rationals. The formal comparison uses the resultants directly.

**Could the 23 labels simply be residues modulo 23?** At 10 the cubic and its derivative vanish modulo 23. At 12 the quartic and the screening numerator vanish. Among the 2,016 unordered pairs of distinct six-bit words, just two pairs agree at both residues. They are $(18,37)$ and its bitwise complement $(26,45)$. Each of the four words stands alone in the six-digit real partition. Reducing the readings in this way therefore loses distinctions that the common record preserves.

## Map of the compared declarations

The registry-facing statements are in [Challenge.lean](Challenge.lean). The matching proofs are in [Solution.lean](Solution.lean). All names below have the prefix `Seven.`.

| Declaration | Claim |
|---|---|
| `inverse` | The count 23 is equivalent to the two polynomial equations up to exchange. |
| `unique_pair` | The two different roots exist and determine every solution up to exchange. |
| `low_spectrum` | Exactly six counts at most 23 occur, each with a witness. |
| `sharpness` | A second pair agrees for every length through six and gives 19 at seven. |
| `arithmetic` | The discriminant is minus the count and the two quartic resultants are the discriminant and one. |
| `transition` | One word change yields the derivative, a real identity for the count and the normalized quartic factor. |
| `residue_pairs` | The modular root checks and the complete list of simultaneous six-place collisions. |
| `isolated` | All four words in that list are isolated at six places. |

## Context, attribution and scope

The inverse problem connects finite digit overlaps with the common part of two observations. [Gács and Körner](https://cs-web.bu.edu/faculty/gacs/papers/commoninf.pdf) and [Tyagi, Section 2.5](https://web.eng.ucsd.edu/~htyagi/tyagi-thesis13.pdf#page=38) give the probabilistic context. [Nair's formulation](https://arxiv.org/abs/1112.3471) explains why the logarithm of the number of classes measures shared information even without a probability law.

[Breuillard and Varjú](https://arxiv.org/abs/1510.04043) study entropy and growth for one-base sums. [Shrayer](https://arxiv.org/abs/2607.08676) studies how the order of finite binary expansions changes as the base varies, including the parameters where readings coincide. Here the two equality partitions act on the same set of words. The inverse question asks when the number of classes in their join determines **both** bases. The Lean proof uses no result from these papers.

Alexander's earlier [finite-resolution work](https://github.com/stalex444/arithmetic-of-time-finite-resolution) compares exact coincidences and translated grids for particular bases. The factor $x$ in that reading does not change its equality partition for $x>1$. [InfoTheoryLib](https://www.nerini.org/infotheorylib/docs/InfoTheoryLib/Network/CommonInformation.html) has a Lean common-part formulation using the bipartite support graph. Neither development is a dependency. The [gravity calculation](https://github.com/stalex444/dimensional-origin-Newton/blob/main/gravity_correction.py) motivated the quartic expression. The statements here concern arithmetic alone.

The investigator's private working note *Seven digits and the number 23* used a signed-polynomial divisor enumeration. This proof replaces it with inequalities on real intervals and adds a full low-count classification. The note's claims about stabilization at larger lengths and about matching three invariants over arbitrary algebraic integers are outside this comparison. No claim of priority, empirical validation, or a reduction of the 23 common classes to residues is made.

Stephanie Alexander posed the research problem in her PDT work and identified the arithmetic link to investigate. An OpenAI coding agent helped derive the results, devised and implemented the certificate proof, used Python to find finite witnesses, wrote the Lean development and prepared this account. Human review of the finished statements and independent mathematical peer review have not been recorded. Novelty is unknown. The source is available under the [MIT license](LICENSE).

## Reproduction

Use the pinned Lean release with Lake. The project needs Mathlib at the exact revision in the manifest. From the project root run

```sh
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json
```

The eight deliberate holes in the challenge are the comparison targets. The solution and its supporting modules have no holes. The permitted axioms are propositional extensionality, classical choice and quotient soundness. All finite tests in the proof use kernel reduction. See [VERIFICATION.md](VERIFICATION.md) for the precise local checks and their limits.

For an optional human-readable view, run `python3 tools/read_tables.py`. The reader decodes each byte-packed label table and recomputes connectivity by graph search. It prints the complete seven-place partition for the selected pair. It is separate from the proof.

To check the inverse result without the Lean tables, run [tools/check_inverse.py](tools/check_inverse.py) with Python 3 and SymPy. The [verification notes](VERIFICATION.md) explain how factorization reduces the calculation to 10,296 unordered cases.
