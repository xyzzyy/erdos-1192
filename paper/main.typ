#set document(
  title: "Additive bases of order r whose representation function has second moment O(x log log x)",
  author: "Andrew MacKenzie",
)
#set page(paper: "us-letter", margin: (x: 1.0in, top: 0.77in, bottom: 0.77in), numbering: "1")
#set text(font: "New Computer Modern", size: 10.8pt, lang: "en")
#show math.equation: set text(font: "New Computer Modern Math")
#set par(justify: true, leading: 0.65em, spacing: 0.65em, first-line-indent: 1.5em)
#set heading(numbering: (..nums) => numbering("1.1", ..nums))
#show heading.where(level: 1): set text(size: 14pt)
#show heading.where(level: 2): set text(size: 11pt)
#show figure.caption: set text(size: 10pt)
#show figure.where(kind: table): set block(below: 1.1em)
#show table: set par(justify: false)
#show figure.where(kind: "thm"): it => block(width: 100%, breakable: false, above: 1em, below: 1em, align(left, it.body))
#let env(sup, title: none, italic: true, body) = figure(
  kind: "thm", supplement: sup, numbering: "1", outlined: false,
  [#strong[#sup #context counter(figure.where(kind: "thm")).display()#if title != none [ (#title)].] #if italic {emph(body)} else {body}],
)
#let proof(title: none) = emph[Proof#if title != none [ #title].]
#let qed = h(0.45em) + sym.square.stroked
#let EE = $bb(E)$
#let ZN = $ZZ \/ N ZZ$
#let Zm = $ZZ \/ m ZZ$
#let ZQ = $ZZ \/ Q ZZ$
#let dig = math.op("dig")
#let modop = math.op("mod")

#align(center)[
  #text(16pt, weight: "bold")[Additive bases of order $r$ whose representation\ function has second moment $O(x log log x)$]
  #v(0.5em)
  #text(11pt)[Andrew MacKenzie] \
  #text(9pt)[#link("mailto:andrew@xyzzyy.dev")[andrew\@xyzzyy.dev] #h(1em) #link("https://orcid.org/0009-0001-3913-4693")[ORCID: 0009-0001-3913-4693]] \
  #text(9pt)[December 2026]
]
#v(1.0em)
#block(inset: (x: 2.2em))[
  #align(center)[*Abstract*]
  #v(0.35em)
  #set par(first-line-indent: (amount: 1.5em, all: true))
  For a set $A$ of positive integers, let $f_r (n)$ be the number of ordered $r$-tuples in $A$ with sum $n$. Erdős asked whether, for every $r >= 2$, there is a basis $A$ of order $r$ with $sum_(n <= x) f_r (n)^2 << x$. Ruzsa answered this for $r = 2$, while for $r >= 3$ the Erdős–Tetali theorem (for distinct summands) and Táfula’s extension (for ordered sums with repetitions) give second moment $asymp x (log x)^2$, and fixed-radix digit graphs give $O_r (x log x)$. For every fixed $r >= 2$, we construct $A subset.eq NN$ such that every large integer is a sum of $r$ distinct elements of $A$, with $sum_(n <= x) f_r (n)^2 = O_r (x log log (10 x))$ ($x >= 2$) and $|A inter [1, x]| = O_r (x^(1 slash r))$ ($x >= 1$). We build exact $r$-colour tilings of $(ZN)^r$ along a doubly-exponential prime chain by lifting each parent to a random affine line in a colour-disjoint Vandermonde direction, transfer to $Zm$ with bounded carries, and assemble dyadic scales. We also prove matching $Omega_(r, q_0) (log log N)$ lower bounds for iterated Vandermonde lifts starting from modulus $q_0$ (so $Omega_r (log log N)$ for the constructed start $Q_0 = 2 r + 2$), $Omega(k p^(r-1))$ bounds for strict digit graphs, and the cyclic prime-power tiling obstruction. Lean 4 verifies these results using only its standard axioms.
]

#v(1.5em)
= Introduction

Let $A subset.eq NN = {1, 2, dots}$ be a set of positive integers and fix an integer $r >= 2$. We call $A$ a *basis of order $r$* if every sufficiently large integer can be written as a sum of $r$ elements of $A$, with repetitions allowed. Counting ordered $r$-tuples from $A$ that sum to $n$, its *representation function* is
$ f_r (n) = f_(r, A) (n) = \#{(a_1, dots, a_r) in A^r : a_1 + dots.c + a_r = n}. $
For any basis of order $r$, summing over $n <= x$ gives $sum_(n <= x) f_r (n) >= x - O_A (1)$, so Cauchy–Schwarz forces $sum_(n <= x) f_r (n)^2 >= x - O_A (1)$. A linear second moment is therefore the smallest possible.

Erdős and Rényi @ER60 showed by the probabilistic method that there is a sequence $a_1 < a_2 < dots.c$ with $a_k < c k^r$ and $sum_(n <= x) f_r (n)^2 < C x$. Such a sequence need not be a basis. Erdős (@Erd80, p. 99) wrote: “Probably (10) holds even for a basis of order $r$” (where (10) is the bound $sum_(n <= x) f_r (n)^2 < C x$). This is Problem \#1192 on the Erdős problems website @EP1192.

#block(width: 100%, inset: (left: 1.8em, right: 1.8em, top: 0.35em, bottom: 0.35em))[
  #set par(first-line-indent: 0em)
  *Problem (Erdős).* Is there, for every $r >= 2$, a basis $A$ of order $r$ with $sum_(n <= x) f_r (n)^2 << x$?
]

The problem is a mean-square relative of the Erdős–Turán conjecture, which asks whether the representation function of a basis of order $2$ must be unbounded. Ruzsa @Ruz90 answered the problem for $r = 2$ by constructing a “just basis,” an order-$2$ basis whose representation function is bounded in mean square. Tang @Tan08 @Tan10 gave explicit constants for Ruzsa’s construction, and recent work of Ding, Sun, and Zhao @DSZ26 sharpens the pointwise upper bound for cyclic bases of order $2$.

For $r >= 3$ the problem is open. The classical benchmark is the Erdős–Tetali theorem @ET90: for every $r >= 2$ there is a basis of order $r$ whose representation function into _distinct_ summands is $Theta(log n)$. Táfula’s extension @Taf19 gives the corresponding $Theta(log n)$ benchmark for ordered representations with repetitions permitted, hence $sum_(n <= x) f_r (n)^2 asymp x (log x)^2$. Vu’s thin Waring bases @Vu00 have logarithmic representation functions as well. On the other hand, a basis that is only thin, meaning $|A inter [1, x]| asymp x^(1 slash r)$, can have a polynomially larger second moment; see @rem-RS. Version 1.0 of this paper (archived under the same concept DOI) used fixed-radix strict digit graphs on $(ZZ \/ p^k ZZ)^r$ to reach $O_r (x log x)$. Here we reduce the logarithmic loss to a doubly-logarithmic factor. Write $L(x) = log log (10 x)$ using natural logarithms; note that $L(x) > 0$ for all $x >= 1$ since $10 > e$.

#env("Theorem")[
  #set enum(numbering: "(i)")
  For every integer $r >= 2$ there is a set $A subset.eq NN$ with the following properties.
  + Every sufficiently large integer is a sum of $r$ distinct elements of $A$.
  + For all $x >= 2$,
    $ sum_(n <= x) f_r (n)^2 <= C_r thin x log log (10 x). $
  + $|A inter [1, x]| <= C_r thin x^(1 slash r)$ for all $x >= 1$.

  Here $C_r$ depends only on $r$.
] <thm-main>

Clearly (ii) also bounds the second moment of the number of unordered representations, and of the number of representations by distinct summands. By (iii), for each $1 <= j < r$, at most $O_r (x^(j slash r)) = o(x)$ integers up to $x$ are sums of $j$ elements of $A$, so $A$ has exact order $r$. If one wants every $n >= 0$, not just every large $n$, to be a sum of exactly $r$ elements (as in Erdős’s formulation), replace $A$ by $A' = A union {0} union ([1, N_0] inter ZZ)$ for a suitable $N_0$. Since $E_r^ZZ (A(x)) <= sum_(n <= r x) f_r (n)^2 = O_r (x log log (10 x))$, applying @lem-union to $A' inter [0, x]$ changes the constants in (ii) and (iii) without changing the growth rate $O_r (x log log (10 x))$. Distinctness of the summands is then lost for small $n$. Lean 4 verifies the unordered/distinct moment bounds, the $C^j x^(j slash r)$ suborder count bound together with $C^j x^(j slash r) slash x -> 0$, and the all-$n >= 0$ variant alongside @thm-main.

The main step is a cyclic version with simultaneous control of all lower additive energies. For a finite set $B$ in an abelian group $G$ we write $E_j^G (B)$ for its $j$-fold additive energy; see @sec-energy.

#env("Theorem")[
  For every $r >= 2$ there is $C'_r > 0$ such that for every $m >= 2$ there is $B subset.eq Zm$ with $r B = Zm$, $|B| <= C'_r m^(1 slash r)$,
  $ E_j^(Zm) (B) <= C'_r m^(j slash r) quad (1 <= j < r), quad E_r^(Zm) (B) <= C'_r m log log (10 m). $
  Moreover, $B$ is a union of $r$ sets $B^((0)), dots, B^((r-1))$ with $B^((0)) + dots.c + B^((r-1)) = Zm$.
] <thm-cyclic>

Suppose that for every $m >= 2$ there were $B subset.eq Zm$ with $r B = Zm$, $|B| <= C m^(1 slash r)$, and $E_r^(Zm) (B) <= C m$. Then the argument of @sec-integers (formalized abstractly as `integer_basis_from_cyclic_family`) would answer Erdős’s problem affirmatively for this $r$. Thus @thm-cyclic falls short of a linear bound by only a factor $log log m$.

*Idea of the proof.* Fix $r >= 2$. In the fixed-radix digit-graph construction on $(ZZ \/ p^k ZZ)^r$, each digit level adds at least a constant multiple of $p^(r-1)$ to the normalized energy $E_r (A_i) slash N^r$, so keeping normalized energy $O_r (log N)$ requires bounded $p$ and $k asymp log m$ steps. Here we replace strict digit graphs by a multi-scale variable-direction affine-line lift. Given an exact $r$-colour tiling $A_0, dots, A_(r-1)$ of $(ZQ)^r$ of sizes $Q$ and any prime $r < p <= 2 Q$, we partition $FF_p$ into $r$ disjoint parts, assign each parent $a in A_i$ a balanced label $s_a$ from part $i$ and an independent uniform offset $b_a in FF_p^r$, and lift $a$ to the affine line $overline(a) + Q thin overline(b_a + t v(s_a)) modop (Q p)$ ($t in FF_p$), where $v(lambda) = (1, lambda, dots, lambda^(r-1))$ is the Vandermonde direction. Because $r$ distinct Vandermonde vectors form an invertible matrix over $FF_p$, the lifted sets tile $(ZZ \/ Q p ZZ)^r$ with exact multiplicity $1$ for every choice of offsets, with no coprimality between $Q$ and $p$ required (@lem-lift-tiling).

Crucially, because $p$ can be as large as $2 Q$, the label multiplicity is $M = O_r (Q slash p)$. A first-moment calculation shows that the expected increase in normalized top energy $e_r = E_r slash |F|^r$ is bounded by a constant $K_(r, r)$ independent of $p$ and $Q$, while the expected normalized lower energies $e_j$ ($1 <= j < r$) contract by $p^(j-r) <= 1 slash p$ plus a constant $K_(r, j)$ (@prop-step-moment). Since $e_r (F') >= e_r (F)$ deterministically by Cauchy–Schwarz, the nonnegative combined potential $Z = (e_r (F') - e_r (F)) + sum_(j < r) e_j (F')$ lets us choose offsets simultaneously so that every lower energy stays $O_r (1)$ while $e_r$ grows by at most $O_r (1)$ per step (@cor-multiscale). By Bertrand’s postulate, $Q$ can nearly square at each step, reaching $N asymp_r m^(1 slash r)$ in $t = O(log log (10 m))$ steps (@lem-chain). Carry-corrected base-$N$ encoding transfers the tiling to $Zm$ (@sec-cyclic), and dyadic translates produce the integer basis (@sec-integers).

The factor $log log N$ is sharp for the group-$G_N$ energy of iterated Vandermonde lifts. In @sec-remarks we prove via discrete Fourier analysis on $(ZN)^r$ that every iterated Vandermonde lift—for any choice of labels and offsets—satisfies $E_r (F) slash N^r >= c_(r, Q_0) log log (10 N)$ (@thm-tree-sharp), because each intermediate projection shell contributes a positive constant to normalized energy while the $Q$ internal fibre lines at step $Q -> Q p$ force $E_r slash N^r >= (p slash Q)^(r-1)$. We also prove the strict digit-graph lower bound $Omega(k p^(r-1))$ (@prop-strict-graph) and retain the cyclic prime-power tiling obstruction $Omega_(p, r) (m log m)$ (@prop-obstruction). Lean 4 formally verifies @thm-main, @thm-cyclic, every numbered lemma, proposition, and corollary in @sec-energy through @sec-remarks, and the stated inequalities of @rem-RS, using only its standard axioms (@sec-lean); @rem-scope and the informal commentary in @sec-remarks are not formalized statements.

= Notation and energy inequalities <sec-energy>

Let $G$ be an abelian group and $D subset.eq G$ a finite set. For $j >= 1$ and $t in G$, let
$ R_(j, D) (t) = \#{(d_1, dots, d_j) in D^j : d_1 + dots.c + d_j = t}, quad E_j^G (D) = sum_(t in G) R_(j, D) (t)^2. $
Thus $E_j^G (D)$ counts pairs of ordered $j$-tuples from $D$ with equal sums, and $E_1^G (D) = |D|$. We drop the superscript when the group is clear. Energy is monotone under inclusion and invariant under translations and group automorphisms. For $A subset.eq NN$ and $x >= 1$, write $A(x) = A inter [1, x]$. Since all elements are positive, $f_(r, A) (n) = R_(r, A(x)) (n)$ for $n <= x$, so
#set math.equation(numbering: "(1)")
$ sum_(n <= x) f_r (n)^2 <= E_r^ZZ (A(x)). $ <eq-moment-energy>
#set math.equation(numbering: none)

#env("Lemma", title: [Shift bound])[
  For every $u in G$, the number of pairs of $j$-tuples from $D$ whose sums differ by $u$ is
  $ sum_(t in G) R_(j, D) (t) R_(j, D) (t - u) <= E_j^G (D). $
] <lem-shift>

#proof() This is the Cauchy–Schwarz inequality together with the translation invariance of $sum_t R_(j, D) (t - u)^2$. #qed

#env("Lemma", title: [Union inequality])[
  Let $G = ZZ$ or $G = Zm$, let $D_1, dots, D_h subset.eq G$ be finite, and let $j >= 1$. Then
  #set math.equation(numbering: "(1)")
  $ E_j (union.big_(i=1)^h D_i)^(1/(2j)) <= sum_(i=1)^h E_j (D_i)^(1/(2j)). $ <eq-union>
  #set math.equation(numbering: none)
  In particular, $E_j (union.big_(i <= h) D_i) <= h^(2j) max_i E_j (D_i)$.
] <lem-union>

#proof() Let $mu$ be Lebesgue measure on $[0, 1)$ if $G = ZZ$, and the uniform probability measure on ${0, 1 slash m, dots, (m - 1) slash m}$ if $G = Zm$. Put $P_D (theta) = sum_(a in D) e^(2 pi i a theta)$. Then $|P_D|^(2j) = sum_(t, t') R_(j, D) (t) R_(j, D) (t') e^(2 pi i (t - t') theta)$, and orthogonality gives $E_j (D) = norm(P_D)_(L^(2j) (mu))^(2j)$. Assigning each element of the union to the first $D_i$ containing it produces disjoint $D'_i subset.eq D_i$ with $P_(union D_i) = sum_i P_(D'_i)$. Minkowski’s inequality in $L^(2j) (mu)$ and monotonicity of energy give @eq-union. #qed

= Variable-direction Vandermonde lifts <sec-lift>

Fix $r >= 2$. For $Q >= 1$, write $G_Q = (ZQ)^r$. For a finite set $F subset.eq G_Q$ of size $Q$ and $j >= 1$, define its normalized $j$-fold energy by
$ e_j (F) = (E_j^(G_Q) (F)) / Q^j. $
We say that an $r$-tuple of sets $A = (A_0, dots, A_(r-1))$ in $G_Q$ is an _exact $r$-colour tiling_ of $G_Q$ if $|A_i| = Q$ for every $0 <= i < r$ and the addition map $A_0 times dots.c times A_(r-1) -> G_Q$ is a bijection.

#env("Definition", title: [One-step Vandermonde lift], italic: false)[
  Let $Q >= 1$, let $p >= 2$ be prime, and let $F subset.eq G_Q$. For $lambda in FF_p$, define the Vandermonde direction vector
  $ v(lambda) = (1, lambda, lambda^2, dots, lambda^(r-1)) in FF_p^r. $
  Given a label map $s : G_Q -> FF_p$ and an offset map $b : G_Q -> FF_p^r$, define the lifted set $F' subset.eq G_(Q p)$ by
  $ F' = {overline(a) + Q thin overline(b(a) + t thin v(s(a))) modop (Q p) : a in F, thin t in FF_p}, $
  where bars denote coordinatewise least nonnegative representatives in ${0, dots, Q - 1}$ and ${0, dots, p - 1}$, respectively.
] <def-lift>

For any modulus $Q >= 1$ and $0 <= i < r$, let $A_i^((0)) subset.eq G_Q$ be the $i$-th coordinate axis, consisting of all vectors supported in coordinate $i$.

#env("Lemma", title: [Base axes])[
  For every $Q >= 1$, the coordinate axes $A_0^((0)), dots, A_(r-1)^((0))$ form an exact $r$-colour tiling of $G_Q$, and for every $j >= 1$ and every $i$, $E_j^(G_Q) (A_i^((0))) = Q^(2 j - 1)$, hence $e_j (A_i^((0))) = Q^(j - 1)$.
] <lem-axes>

#proof() Every $y in G_Q$ splits uniquely as $sum_(i=0)^(r-1) y_i e_i$. In an ordered $j$-tuple pair on one axis with equal sum, the first $2 j - 1$ coordinates are free and fix the last coordinate uniquely. #qed

#env("Lemma", title: [Exact tiling of the Vandermonde lift])[
  Let $Q >= 1$, let $p > r$ be prime, and let $A_0, dots, A_(r-1)$ be an exact $r$-colour tiling of $G_Q$. Suppose the labels $s_i : G_Q -> FF_p$ take values in pairwise disjoint subsets $I_0, dots, I_(r-1) subset.eq FF_p$. Then for every choice of offsets $b_0, dots, b_(r-1) : G_Q -> FF_p^r$, the lifted sets $A'_0, dots, A'_(r-1) subset.eq G_(Q p)$ satisfy $|A'_i| = Q p$ and form an exact $r$-colour tiling of $G_(Q p)$.
] <lem-lift-tiling>

#proof() Changing a high representative modulo $p$ adds a multiple of $Q p$, so each element $x = overline(a) + Q thin overline(b_i (a) + t thin v(s_i (a))) modop (Q p)$ recovers $a$ by reduction modulo $Q$. Subtracting $overline(a)$ and dividing by $Q$ yields $b_i (a) + t thin v(s_i (a)) in FF_p^r$, whose zeroth coordinate is $b_i (a)_0 + t$ since $v(s)_0 = 1$. Hence $(a, t) |-> x$ is injective and $|A'_i| = Q p$.

Now let $y in G_(Q p)$. Reducing modulo $Q$ yields a unique parent tuple $(a_0, dots, a_(r-1)) in A_0 times dots.c times A_(r-1)$ with $sum_i a_i equiv y modop Q$. Subtracting $sum_i overline(a_i)$ from $overline(y)$ and dividing by $Q$ gives a vector $w in FF_p^r$. A choice of parameters $(t_0, dots, t_(r-1)) in FF_p^r$ lifts to sum $y$ in $G_(Q p)$ if and only if
$ sum_(i=0)^(r-1) t_i thin v(s_i (a_i)) = w - sum_(i=0)^(r-1) b_i (a_i) quad "in" FF_p^r. $
Because $I_0, dots, I_(r-1)$ are pairwise disjoint, the labels $s_0 (a_0), dots, s_(r-1) (a_(r-1))$ are pairwise distinct in the field $FF_p$. By the Vandermonde determinant identity, $det (v(s_0 (a_0)), dots, v(s_(r-1) (a_(r-1)))) = product_(0 <= i < l < r) (s_l (a_l) - s_i (a_i)) != 0$, so $(t_0, dots, t_(r-1))$ is uniquely determined. No coprimality between $Q$ and $p$ is used. #qed

When $r < p <= 2 Q$, we partition $FF_p$ into $r$ disjoint subsets $I_0, dots, I_(r-1)$ of size at least $floor(p slash r) >= 1$ and assign the $Q$ parents of $A_i$ to labels in $I_i$ so that each label occurs at most
#set math.equation(numbering: "(1)")
$ M = ceil(Q / floor(p slash r)) <= (2 r Q) / p + 1 <= ((2 r + 2) Q) / p $ <eq-M-bound>
#set math.equation(numbering: none)
times, using $floor(u) >= u slash 2$ for $u >= 1$ and $p <= 2 Q$.

#env("Proposition", title: [One-step energy recurrence and monotonicity])[
  #set enum(numbering: "(i)")
  Let $r >= 2$, $Q >= 1$, and let $p$ be a prime with $r < p <= 2 Q$. Fix a colour $F subset.eq G_Q$ of size $Q$ and a label map $s : G_Q -> FF_p$ in which every label appears at most $M <= (2 r + 2) Q slash p$ times on $F$. Let $b : F -> FF_p^r$ be chosen uniformly at random (independent uniform offsets per parent).
  + For every realization of $b$, $e_r (F'(b)) >= e_r (F)$.
  + For every $1 <= j <= r$,
    $ EE_b [e_j (F'(b))] <= p^(j - r) e_j (F) + K_(r, j), $
    where $K_(r, j) = j^(2 j) (2 r + 2)^j$ depends only on $r$ and $j$.
] <prop-step-moment>

#proof() _(i) Deterministic monotonicity._ Fix $b$. Above each parent sum $y in G_Q$ there are $p^r$ residue classes $z in G_(Q p)$ reducing to $y$, and their representation counts $R_(r, F') (z)$ sum to $p^r R_(r, F) (y)$ because every parent $r$-tuple summing to $y$ has $p^r$ choices of parameters $(t_1, dots, t_r) in FF_p^r$. Cauchy–Schwarz gives $sum_(z equiv y) R_(r, F') (z)^2 >= p^r R_(r, F) (y)^2$. Summing over $y$ and dividing by $(Q p)^r$ gives $e_r (F') >= e_r (F)$.

_(ii) First-moment calculation._ Fix $1 <= j <= r$ and condition on an ordered pair of parent $j$-tuples $(bold(a), bold(a')) in F^j times F^j$. If $sum_u a_u != sum_u a'_u$ in $G_Q$, then no lift has equal sums in $G_(Q p)$. Suppose $sum_u a_u = sum_u a'_u$ in $G_Q$, and let $c in FF_p^r$ be the fixed carry vector $(sum_u overline(a_u) - sum_u overline(a'_u)) / Q modop p$. For fixed parameters $(bold(t), bold(t')) in FF_p^j times FF_p^j$, the lifted $j$-tuples have equal sums in $G_(Q p)$ if and only if
$ sum_(u=1)^j (b(a_u) - b(a'_u)) + sum_(u=1)^j (t_u v(s(a_u)) - t'_u v(s(a'_u))) + c = 0 quad "in" FF_p^r. $

_Case 1: unequal multisets._ If $bold(a)$ and $bold(a')$ do not have the same multiset of parents, some parent $a^* in F$ has net multiplicity $mu in ZZ$ with $1 <= |mu| <= j <= r < p$. Because $p$ is prime, $mu$ is invertible in $FF_p$. Conditioning on $(bold(t), bold(t'))$ and all offsets $b(a)$ for $a != a^*$, the equation fixes $b(a^*) in FF_p^r$ uniquely. Thus each of the $p^(2 j)$ parameter pairs lifts with probability $p^(-r)$, contributing $p^(2 j - r)$ in expectation. Across all unequal-multiset equal-sum parent pairs, this contributes at most $p^(2 j - r) E_j^(G_Q) (F)$, which after dividing by $(Q p)^j$ is at most $p^(j - r) e_j (F)$.

_Case 2: equal multisets._ If $bold(a)$ and $bold(a')$ have the same multiset of parents, both the carry $c$ and all offsets $b(a)$ cancel identically. Let $d in {1, dots, j}$ be the number of distinct labels appearing among $s(a_1), dots, s(a_j)$, say $lambda_1, dots, lambda_d in FF_p$. The condition reduces to $sum_(l=1)^d (sum_(s(a_u) = lambda_l) t_u - sum_(s(a'_u) = lambda_l) t'_u) v(lambda_l) = 0$ in $FF_p^r$. Since $d <= j <= r$, the first $d$ rows of the Vandermonde columns $v(lambda_1), dots, v(lambda_d)$ have nonzero determinant, so the vectors are linearly independent over $FF_p$. Thus all $d$ bracketed scalar differences vanish, leaving $2 j - d$ free coordinates in $FF_p$ and hence exactly $p^(2 j - d)$ lifting parameter pairs for every $b$.

Let $D_(j, d)$ be the number of equal-multiset parent pairs $(bold(a), bold(a')) in F^j times F^j$ with $d$ distinct labels. Partitioning the $j$ positions of $bold(a)$ by label takes at most $j^j$ ways; choosing one representative parent per block takes at most $Q^d$ ways; filling the remaining $j - d$ positions within their label classes takes at most $M^(j - d)$ ways; and permuting $bold(a)$ to form $bold(a')$ takes at most $j!$ ways. Thus $D_(j, d) <= j! thin j^j Q^d M^(j - d)$. Using @eq-M-bound and $j! thin j <= j^j$ (valid for all $j >= 1$),
$ sum_(d=1)^j (p^(2 j - d) D_(j, d)) / (Q p)^j = sum_(d=1)^j p^(j - d) (D_(j, d)) / Q^j <= j! thin j^j dot j (2 r + 2)^(j - 1) <= j^(2 j) (2 r + 2)^j = K_(r, j). $
Combining Cases 1 and 2 proves (ii). #qed

#env("Corollary", title: [Simultaneous choice and multi-scale induction])[
  For every integer $r >= 2$, there exist constants $C_"low", C_"top" > 0$ depending only on $r$ with the following property. Let $p_1, dots, p_t$ be any list of primes such that, setting $Q_0 = 2 r + 2$ and $Q_k = Q_0 product_(l=1)^k p_l$, each prime satisfies $r < p_(k+1) <= 2 Q_k$ ($0 <= k < t$). Put $N = Q_t$. Then there is an exact $r$-colour tiling $A = (A_0, dots, A_(r-1))$ of $G_N$ obtained by $t$ iterated Vandermonde lifts from the coordinate axes at $Q_0$ such that, for every colour $0 <= i < r$,
  $ E_j^(G_N) (A_i) <= C_"low" N^j quad (1 <= j < r), quad E_r^(G_N) (A_i) <= C_"top" (1 + t) N^r. $
] <cor-multiscale>

#proof() Set $S(F) = sum_(j=1)^(r-1) e_j (F)$ and $K = sum_(j=1)^r K_(r, j)$. At any step $Q -> Q p$ with $r < p <= 2 Q$ (hence $p >= 3$) and balanced colour-disjoint labels, fix a colour $F = A_i$ and consider the random variable
$ Z(b) = (e_r (F'(b)) - e_r (F)) + S(F'(b)). $
By @prop-step-moment(i), $Z(b) >= 0$ for every $b$. By @prop-step-moment(ii) and $p^(j - r) <= 1 / p$ for $1 <= j < r$,
$ EE_b [Z(b)] <= K + (S(F)) / p <= K + 1/3 S(F). $
Pick an offset map $b$ with $Z(b) <= EE_b [Z(b)]$. Then simultaneously
$ S(F') <= K + 1/3 S(F) quad "and" quad e_r (F') <= e_r (F) + K + 1/3 S(F). $
In particular, if $S(F) <= S_"max" := max(S(A_0^((0))), 2 K)$, then $S(F') <= K + 1 slash 3 S_"max" <= S_"max"$, and $e_r (F') <= e_r (F) + K + 1 slash 3 S_"max"$. Because every choice of offsets preserves exact $r$-colour tiling by @lem-lift-tiling, induction over $k = 0, dots, t$ starting from @lem-axes gives $e_j (A_i) <= S_"max"$ for all $1 <= j < r$ and $e_r (A_i) <= e_r (A_0^((0))) + (K + 1 slash 3 S_"max") t$. Setting $C_"low" = S_"max"$ and $C_"top" = max(e_r (A_0^((0))), K + 1 slash 3 S_"max")$ finishes the proof. #qed

#env("Lemma", title: [Doubly-exponential prime chain])[
  For every integer $r >= 2$, there is $C_"chain" > 0$ such that for every integer $m >= 2$ there exists a list of primes $p_1, dots, p_t$ satisfying the step hypothesis $r < p_(k+1) <= 2 Q_k$ ($0 <= k < t$, where $Q_0 = 2 r + 2$ and $Q_k = Q_0 product_(l=1)^k p_l$) whose final product $N = Q_t$ obeys
  $ m <= N^r <= (2 r + 2)^r m, quad N <= (2 r + 2) m^(1 slash r), quad 1 + t <= C_"chain" log log (10 m). $
] <lem-chain>

#proof() Put $X = m^(1 slash r)$. If $Q_0 >= X$, take the empty list ($t = 0$, $N = Q_0$); then $m = X^r <= Q_0^r$ and $N = Q_0 <= (2 r + 2) X$ since $X >= 1$, while $1 <= C_"chain" log log (10 m)$ for $C_"chain" >= 1 / log log 10$.

Otherwise $Q_0 < X$. Starting from $Q_0 = 2 r + 2$, repeatedly choose a prime $p$ in $(floor(Q slash 2), 2 floor(Q slash 2)]$ by Bertrand’s postulate while $Q^2 < X$. Since $Q >= 2 r + 2$, we have $floor(Q slash 2) >= r + 1 > r$, so $r < p <= Q <= 2 Q$ and $Q p <= Q^2 < X$. Moreover $Q p / 2 > (Q / 2)^2$, so $log (Q p / 2) >= 2 log (Q / 2)$. Since $log (Q_0 / 2) = log (r + 1) >= log 3 > 1$, after $s$ such nonfinal steps we have
$ 2^s <= log (Q_s / 2) < log (X / 2) < log (10 m), $
giving $s <= (log log (10 m)) / (log 2)$.

When this loop stops, we have $Q_s < X <= Q_s^2$. Set $y = X / Q_s in (1, Q_s]$ and $n = max(r, floor(y)) in [r, Q_s]$. By Bertrand’s postulate there is a prime $p_(s+1)$ with $n < p_(s+1) <= 2 n$. Then $p_(s+1) > r$, $p_(s+1) <= 2 Q_s$, and $p_(s+1) >= floor(y) + 1 > y$, so $N = Q_s p_(s+1) > X$. Also $n <= r y$ (since $y > 1$ and $r >= 2$), so $p_(s+1) <= 2 r y < (2 r + 2) y$ and $N <= (2 r + 2) X$, whence $m <= N^r <= (2 r + 2)^r m$. Finally $1 + t = s + 2 <= (2 / log log 10 + 1 / log 2) log log (10 m)$. #qed

= Transfer to $ZZ \/ m ZZ$ with carry translates <sec-cyclic>

Encode $G_N = (ZN)^r$ in the integers by
$ phi(z) = sum_(c=0)^(r-1) z_c N^c in [0, N^r - 1], $
using the representatives $z_c in {0, dots, N - 1}$. The map $phi$ is a bijection $G_N -> [0, N^r - 1] inter ZZ$.

#env("Lemma", title: [Encoding])[
  For every $F subset.eq G_N$ and $j >= 1$,
  $ E_j^ZZ (phi(F)) <= (2 j - 1)^(r - 1) E_j^(G_N) (F). $
] <lem-encode>

#proof() Consider two $j$-tuples $bold(x), bold(y) in F^j$ with $sum_u phi(x^((u))) = sum_u phi(y^((u)))$. Let $Delta_c = sum_u x_c^((u)) - sum_u y_c^((u))$ be the difference of the integer coordinate sums. Then $|Delta_c| <= j (N - 1)$ and $sum_c Delta_c N^c = 0$. Set $h_(-1) = 0$. By induction on $c$, define integers $h_c$ ($0 <= c <= r - 2$) with $Delta_c + h_(c-1) = N h_c$ and $sum_(c' >= c + 1) Delta_(c') N^(c' - c - 1) + h_c = 0$, ending with $Delta_(r-1) + h_(r-2) = 0$. If $|h_(c-1)| <= j - 1$, then $N |h_c| <= j(N - 1) + j - 1 = j N - 1$, so $|h_c| <= j - 1$. Thus $sum_u x^((u)) - sum_u y^((u)) = (0, -h_0, dots, -h_(r-2)) modop N$ takes at most $(2 j - 1)^(r - 1)$ values. Applying @lem-shift to each value and using injectivity of $phi$ proves the claim. #qed

#env("Lemma", title: [Reduction modulo $m$])[
  Let $m >= 1$, $M >= 1$, $S subset.eq [0, M - 1] inter ZZ$, and $j >= 1$. Then
  $ E_j^(Zm) (S modop m) <= (2 floor((j(M - 1)) / m) + 1) E_j^ZZ (S). $
] <lem-reduce>

#proof() Choose $S' subset.eq S$ containing exactly one representative of each residue class in $S modop m$. Pairs of $j$-tuples counted by $E_j^(Zm) (S modop m)$ lift injectively to pairs of $j$-tuples from $S'$ whose integer sums differ by $q m$ with $|q| <= floor(j(M - 1) / m)$. Applying @lem-shift in $ZZ$ to each such $q$ and using $E_j^ZZ (S') <= E_j^ZZ (S)$ gives the bound. #qed

#env("Proposition")[
  Let $r >= 2$ and $m >= 2$. Choose the prime chain $p_1, dots, p_t$ and modulus $N = Q_t$ from @lem-chain, and the exact $r$-colour tiling $A_0, dots, A_(r-1)$ of $G_N$ from @cor-multiscale. Define
  #set math.equation(numbering: "(1)")
  $ B_m^((i)) = union.big_(c=0)^(r-1) (phi(A_i) - c N^(i+1)) modop m, quad B_m = union.big_(i=0)^(r-1) B_m^((i)) subset.eq Zm. $ <eq-Bm>
  #set math.equation(numbering: none)
  Then $B_m^((0)) + dots.c + B_m^((r-1)) = Zm$, $|B_m| <= r^2 N <= r^2 (2 r + 2) m^(1 slash r)$, and for every $1 <= j <= r$,
  #set math.equation(numbering: "(1)")
  $ E_j^(Zm) (B_m) <= r^(4 j) (2 j (2 r + 2)^r + 1) (2 j - 1)^(r - 1) max_(0 <= i < r) E_j^(G_N) (A_i). $ <eq-cyclic-energy>
  #set math.equation(numbering: none)
  Consequently there is $C'_r > 0$ depending only on $r$ such that $|B_m| <= C'_r m^(1 slash r)$, $E_j^(Zm) (B_m) <= C'_r m^(j slash r)$ for $1 <= j < r$, and $E_r^(Zm) (B_m) <= C'_r m log log (10 m)$.
] <prop-cyclic>

#proof() _Coverage._ Let $b in {0, dots, m - 1}$. Since $m <= N^r$, $b = phi(z)$ for a unique $z in G_N$. By exact tiling there are $w^((i)) in A_i$ with $sum_i w^((i)) = z$ in $G_N$. In each coordinate $c$, the integer sum $sum_i w_c^((i)) in [0, r(N - 1)]$ equals $z_c + kappa_c N$ with $0 <= kappa_c <= r - 1$. Thus
$ sum_(i=0)^(r-1) phi(w^((i))) = sum_(c=0)^(r-1) (z_c + kappa_c N) N^c = b + sum_(c=0)^(r-1) kappa_c N^(c+1). $
Subtracting $kappa_i N^(i+1)$ from colour $i$ yields integers $phi(w^((i))) - kappa_i N^(i+1)$ whose sum is $b$ in $ZZ$, and whose residue classes modulo $m$ lie in $B_m^((i))$ and sum to $b modop m$.

_Size and energy._ Each of the $r^2$ pieces in @eq-Bm has size at most $N$, so $|B_m| <= r^2 N <= r^2 (2 r + 2) m^(1 slash r)$. Each piece is a translate of $phi(A_i) modop m$ with $phi(A_i) subset.eq [0, N^r - 1]$. Applying @lem-reduce with $M = N^r <= (2 r + 2)^r m$ (so $floor(j(N^r - 1) / m) <= j (2 r + 2)^r$), @lem-encode, and @lem-union with $h = r^2$ gives @eq-cyclic-energy. Substituting @cor-multiscale and @lem-chain (using $N^j <= (2 r + 2)^j m^(j slash r)$ and $1 + t <= C_"chain" log log (10 m)$) proves @thm-cyclic. #qed

= The integer basis <sec-integers>

For $m >= 2$ let $C_m subset.eq {0, dots, m - 1}$ be the set of least nonnegative representatives of $B_m$. Since $C_m -> B_m$ is a bijection and an integer sum equality implies equality modulo $m$,
#set math.equation(numbering: "(1)")
$ E_j^ZZ (C_m) <= E_j^(Zm) (B_m) quad (1 <= j <= r). $ <eq-Cm>
#set math.equation(numbering: none)
Set
$ S_0 = (r(r + 1)) / 2, quad L_0 = S_0 + r - 1, quad T = r + 2 L_0 - 1 - S_0, $
$ A_m = union.big_(ell=1)^T (C_m + ell m), quad A = union.big_(a >= 1) A_(2^a). $

#proof(title: [of @thm-main]) _Coverage by distinct summands._ Every integer $n >= 2 L_0$ lies in $[L_0 m, 2 L_0 m)$ for some dyadic $m = 2^a$, $a >= 1$. Write $n = t m + b$ with $0 <= b < m$, so $L_0 <= t <= 2 L_0 - 1$. By @prop-cyclic there are $c_1, dots, c_r in C_m$ with $sum_(i=1)^r c_i equiv b modop m$. Since $0 <= sum_(i=1)^r c_i <= r(m - 1)$, we have $sum_(i=1)^r c_i = b + q m$ with $0 <= q <= r - 1$, so $S_0 <= t - q <= 2 L_0 - 1$. Take shifts $ell_i = i$ ($1 <= i <= r - 1$) and $ell_r = r + (t - q - S_0)$. These are distinct integers in $[1, T]$ summing to $t - q$. The elements $c_i + ell_i m in A_m$ lie in the disjoint intervals $[ell_i m, (ell_i + 1) m)$, hence are pairwise distinct and sum to $n$.

_Energy and density._ Let $x >= 2$ and $J = floor(log_2 x)$. Every element of $A_(2^a)$ is at least $2^a$, so $A(x) subset.eq union.big_(a=1)^J union.big_(ell=1)^T (C_(2^a) + ell 2^a)$. Since $L(y) = log log (10 y)$ is positive and nondecreasing on $[2, infinity)$, for every $1 <= a <= J$ we have $E_r^ZZ (C_(2^a)) <= C'_r thin 2^a L(x)$ by @eq-Cm and @prop-cyclic. Applying @lem-union and translation invariance,
$ E_r^ZZ (A(x))^(1/(2r)) &<= T thin (C'_r L(x))^(1/(2r)) sum_(a=1)^J 2^(a/(2r)) \
  &<= (T thin (C'_r L(x))^(1/(2r))) / (1 - 2^(-1/(2r))) thin x^(1/(2r)). $
Raising to the $2 r$-th power and applying @eq-moment-energy yields $sum_(n <= x) f_r (n)^2 <= C_r thin x log log (10 x)$ for all real $x >= 2$. Similarly, $|A(x)| <= sum_(a=1)^J T |C_(2^a)| <= T C'_r sum_(a=1)^J 2^(a slash r) = O_r (x^(1 slash r))$ for $x >= 2$, while $A(x) = emptyset$ for $1 <= x < 2$ since $min A >= 2$. #qed

= Sharpness, obstructions, and why the method stops at $x log log x$ <sec-remarks>

== Sharpness of the Vandermonde multi-scale lift

The factor $log log N$ is inherent to the group-$G_N$ energy of iterated Vandermonde lifts on $(ZN)^r$: no choice of labels or offsets can beat it (we do not prove a matching lower bound directly for the projected cyclic energy $E_r^(Zm) (B_m)$).

A _fibre line_ for a step $q -> q p$ ($q >= 1$, $p >= 2$ prime) in $G_(q p)$ is a coset $L = x + {t dot q v : t in ZZ \/ p ZZ}$ of a cyclic subgroup of order $p$, where $x in G_(q p)$ and $v in (ZZ \/ p ZZ)^r$ satisfies $v_0 = 1$.

#env("Theorem", title: [Fourier shell bound and $Omega_r (log log N)$ sharpness])[
  #set enum(numbering: "(i)")
  Fix $r >= 2$ and let $1 <= q_0 divides q_1 divides dots.c divides q_t = N$ with step ratios $b_l = q_l slash q_(l-1) >= 2$.
  + _(Fourier shell lower bound.)_ If $F subset.eq G_N$ has size $N$ and for every $0 <= l <= t$ its reduction modulo $q_l$ maps $F$ onto $q_l$ points with uniform fibre size $N slash q_l$, then
    $ (E_r^(G_N) (F)) / N^r >= 1 + sum_(l=1)^t ((1 - b_l^(-(r-1)))^r) / ((1 - b_l^(-r))^(r-1)) >= 1 + (1 - 2^(-(r-1)))^r t. $
  + _(Internal fibre-line step bound.)_ If $q p divides N$ ($q >= 1$, $p >= 2$ prime), $F subset.eq G_N$ has uniform fibre size $N slash (q p)$ over its reduction $F_(q p) subset.eq G_(q p)$, and $F_(q p)$ contains $q$ disjoint fibre lines in $G_(q p)$, then
    $ (E_r^(G_N) (F)) / N^r >= (p slash q)^(r - 1). $
  + _(Sharpness for iterated Vandermonde lifts.)_ For every starting modulus $q_0 >= 2$, there is an explicit constant $c_(r, q_0) > 0$ such that for any list of primes $p_1, dots, p_t >= 2$ with $N = q_0 product_(l=1)^t p_l$ and any single colour $F subset.eq G_N$ obtained by $t$ iterated applications of @def-lift from any base set of size $q_0$ (with arbitrary labels and offsets),
    $ (E_r^(G_N) (F)) / N^r >= c_(r, q_0) log log (10 N). $
] <thm-tree-sharp>

#proof() Let $hat(1_F) (xi) = sum_(x in F) e(chevron.l x, xi chevron.r slash N)$ be the unnormalized discrete Fourier transform on $G_N$, so $E_r (F) = N^(-r) sum_(xi in G_N) |hat(1_F) (xi)|^(2 r)$. For any $q divides N$, let $H_q subset.eq G_N$ be the subgroup of frequencies pulled back from $G_q$ ($|H_q| = q^r$). By character orthogonality on $G_q$, for every chain modulus $q = q_l$ ($0 <= l <= t$),
$ sum_(xi in H_(q_l)) |hat(1_F) (xi)|^2 = q_l^r sum_(y in G_(q_l)) |F inter pi_(q_l)^(-1) (y)|^2 = q_l^r dot q_l (N slash q_l)^2 = N^2 q_l^(r-1). $
For each $1 <= l <= t$, the disjoint frequency shell $H_(q_l) without H_(q_(l-1))$ has size $q_l^r - q_(l-1)^r = q_l^r (1 - b_l^(-r))$ and squared Fourier mass $N^2 q_l^(r-1) (1 - b_l^(-(r-1)))$. Applying Hölder’s inequality on each shell and adding the trivial frequency $xi = 0 in H_(q_0)$ (which contributes $N^(2 r) slash N^(2 r) = 1$) gives (i).

For (ii), restricting the $2 r$-th moment sum to $H_(q p)$ shows that Fourier pullback does not increase normalized energy: $E_r (F) slash N^r >= E_r (F_(q p)) slash (q p)^r$. Each fibre line $L_a = x_a + {t dot q v_a : t in ZZ \/ p ZZ}$ has $|L_a| = p$ (since $(v_a)_0 = 1$), and its elements form a coset of a cyclic subgroup of order $p$, so $E_r (L_a) = p^(2 r - 1)$. Disjointness gives $E_r (F_(q p)) >= q p^(2 r - 1)$, hence $E_r (F) slash N^r >= q p^(2 r - 1) slash (q p)^r = (p slash q)^(r - 1)$.

For (iii), every iterated Vandermonde lift satisfies the uniform projection hypothesis at every intermediate modulus $q_l = q_0 product_(i <= l) p_i$ and projects modulo $q_l$ to $q_(l-1)$ disjoint fibre lines of step $q_(l-1) -> q_(l-1) p_l$ (whose direction vector $v(lambda)$ has zeroth coordinate $1$). Applying (i) to the chain $q_0 divides q_1 divides dots.c divides q_t = N$ and writing $K = E_r (F) slash N^r >= 1$, we get $t <= (1 - 2^(-(r-1)))^(-r) K$. By (ii), $p_l slash q_(l-1) <= K^(1 slash (r - 1))$, so $q_l = q_(l-1) p_l <= K^(1 slash (r - 1)) q_(l-1)^2$ for every $l$. Iterating this recurrence yields the explicit bound
$ log log (10 N) <= (log (10 q_0) + 1 + (log 3) / (1 - 2^(-(r-1)))^r) K, $
so (iii) holds with $c_(r, q_0) = (log (10 q_0) + 1 + (log 3) / (1 - 2^(-(r-1)))^r)^(-1)$. #qed

== Why strict digit graphs stop at $x log x$

Let $r >= 2$, $p >= 2$, $k >= 1$, and $N = p^k$. A _strict digit table_ $U = (U_(a, d, v))$ assigns a digit in ${0, dots, p - 1}$ to each $1 <= a <= r - 1$, $1 <= d <= k - 1$, and $0 <= v < p^d$. Define
$ g_a (t) = sum_(d=1)^(k-1) p^d thin U_(a, d, thin t modop p^d) quad (0 <= t < N), $
the _strict digit graph_ $D(U) = {(t, g_1 (t), dots, g_(r-1) (t)) : 0 <= t < N} subset.eq (ZN)^r$, and for $i in ZZ \/ r ZZ$ its cyclic coordinate rotation $D_i (U) = {(y_(c-i))_c : y in D(U)}$. Note that $dig_d (g_a (t))$ depends only on $t modop p^d$, so the mixed projection onto $ZZ \/ p^d ZZ times (ZZ \/ p^(d+1) ZZ)^(r-1)$ has $p^d$ fibres of uniform size $p^(k-d)$ at every digit $0 <= d < k$. The same Fourier shell method explains why strict digit graphs cannot exploit large primes $p$.

#env("Proposition", title: [Strict digit-graph energy lower bound])[
  Let $r >= 2$, $p >= 2$, and $k >= 1$. For every strict digit table $U$ on $(ZZ \/ p^k ZZ)^r$ and every rotated colour $D_i = D_i (U)$,
  $ (E_r^G (D_i)) / (p^k)^r >= 1 + k thin p^(r - 1) (1 - p^(-(r - 1)))^r. $
] <prop-strict-graph>

#proof() For each $0 <= d < k$, let $Lambda_d subset.eq H_(p^(d+1))$ be the frequency subgroup pulled back from $ZZ \/ p^d ZZ times (ZZ \/ p^(d+1) ZZ)^(r-1)$, of size $p^(r d + r - 1)$, and let $Lambda_(-1) = {0}$ (the trivial frequency $xi = 0$, which contributes $1$ to $E_r (D) slash (p^k)^r$). Because the mixed projection of $D(U)$ onto $ZZ \/ p^d ZZ times (ZZ \/ p^(d+1) ZZ)^(r-1)$ has $p^d$ fibres of size $p^(k - d)$, Parseval gives squared mass $(p^k)^2 p^((r - 1)(d + 1))$ on $Lambda_d$. Subtracting the previous band $Lambda_(d-1) subset.eq H_(p^d) subset.eq Lambda_d$ (which has squared mass at most $(p^k)^2 p^((r - 1) d)$) leaves squared mass at least $(p^k)^2 p^((r - 1)(d + 1)) (1 - p^(-(r - 1)))$ on at most $p^(r d + r - 1)$ frequencies. These shells $Lambda_d without Lambda_(d-1)$ are pairwise disjoint across $0 <= d < k$. Hölder’s inequality on each shell contributes at least $p^(r - 1) (1 - p^(-(r - 1)))^r$ to $E_r (D) slash (p^k)^r$, and coordinate rotation preserves energy. #qed

Because @prop-strict-graph charges $Omega(p^(r - 1))$ at every level, keeping the normalized group-$G_N$ energy cost per digit level $O_r (1)$ requires bounded $p$ and $k asymp log N$, stopping at $O_r (x log x)$. Variable-direction affine lines remove the $p^(r - 1)$ factor per shell and permit $p$ to grow up to $2 Q$, replacing $log N$ steps by $log log N$ steps.

== Tilings of cyclic $p$-groups

For completeness, we recall the structural obstruction in cyclic prime-power groups $ZZ \/ p^L ZZ$. For $A subset.eq ZZ \/ p^L ZZ$ and $0 <= j <= L$, let $pi_j : ZZ \/ p^L ZZ -> ZZ \/ p^j ZZ$ be reduction, and define the _collision support_ $P_j (A) = |A|^2 / sum_(y in ZZ \/ p^j ZZ) |A inter pi_j^(-1) (y)|^2$.

#env("Lemma", title: [Projection inequality])[
  For every prime $p$, every $L >= 0$, every $r >= 2$, and every nonempty $A subset.eq ZZ \/ p^L ZZ$,
  $ (E_r (A)) / p^L >= (1 - p^(-(r-1)/r))^r ((|A|^r) / p^L)^2 sum_(j=0)^L p^j / (P_j (A)^r). $
] <lem-projection>

#proof() Write $hat(1_A) (xi) = sum_(a in A) e(a xi slash p^L)$, let $Lambda_j$ be the frequencies of order dividing $p^j$ with $Lambda_(-1) = emptyset$, and put $S_j = Lambda_j without Lambda_(j-1)$ ($|S_j| <= p^j$). Parseval gives $sum_(xi in Lambda_j) |hat(1_A) (xi)|^2 = |A|^2 ell_j$ with $ell_j = p^j slash P_j (A)$ (and $ell_(-1) = 0$). Set $rho = p^(-(r-1) slash r)$, $y_j = p^(j slash r) slash P_j (A)$ (with $y_(-1) = 0$), and $z_j = y_j - rho y_(j-1) >= 0$. Then $y_j = sum_(i=0)^j rho^(j-i) z_i$, so Hölder’s inequality on each shell and Young’s inequality ($norm(y)_(ell^r) <= (1 - rho)^(-1) norm(z)_(ell^r)$) yield the result. #qed

#env("Proposition", title: [Constant-multiplicity tiling obstruction])[
  Let $p$ be prime, $L >= 1$, $r >= 2$, $lambda >= 1$, and let $A_1, dots, A_r subset.eq ZZ \/ p^L ZZ$ satisfy $1_(A_1) * dots.c * 1_(A_r) equiv lambda$ on $ZZ \/ p^L ZZ$. Then
  $ 1/r sum_(i=1)^r (E_r (A_i)) / p^L >= (1 - p^(-(r-1)/r))^r thin lambda thin (L + 1). $
  In particular, if $B supset.eq A_1 union dots.c union A_r$, then $E_r (B) >= (1 - p^(-(r-1)/r))^r lambda (L + 1) p^L$.
] <prop-obstruction>

#proof() Writing $A_i (x) = sum_(a in A_i) x^a$, the tiling hypothesis forces each irreducible cyclotomic polynomial $Phi_(p^j)$ ($1 <= j <= L$) to divide some $A_(i(j))$, which gives $P_j (A_(i(j))) = p thin P_(j-1) (A_(i(j)))$ while $P_j (A_i) >= P_(j-1) (A_i)$ for the remaining $i$. Hence $Delta_j := p^(-j) product_i P_j (A_i)$ satisfies $Delta_j slash Delta_(j-1) = p^(-1) product_i (P_j (A_i) slash P_(j-1) (A_i)) >= 1$ and is nondecreasing in $j$, so $Delta_j <= Delta_L = p^(-L) product_i |A_i| = lambda$ for every $0 <= j <= L$. Applying @lem-projection and AM–GM across the $r$ sets gives the bound. #qed

#env("Remark", title: [What is and is not proved], italic: false)[
  #set enum(numbering: "(a)")
  + @thm-tree-sharp proves that $Omega_(r, q_0) (log log N)$ is sharp for the group-$G_N$ energy of every iterated Vandermonde lift starting from modulus $q_0$. It does not by itself exclude a better bound after cyclic projection to $Zm$. Breaking past $O_r (x log log x)$ via the group-$G_N$ upper bound would therefore require moving outside affine-line multi-scale trees (for instance, unrestricted composite fibres without common intermediate prime projections, or non-tiling coverings with varying multiplicities as in Ruzsa’s construction for $r = 2$).
  + @prop-obstruction rules out low-energy ($O(p^L)$) constant-multiplicity tilings of cyclic prime-power groups $ZZ \/ p^L ZZ$ as $L -> infinity$ for fixed $p$, where $L + 1 asymp_p log m$; it does not apply to coverings whose representation function varies, nor to our non-cyclic group $G_N$ with carry translates.
  + Neither @thm-tree-sharp nor @prop-obstruction rules out an affirmative answer to Erdős’s problem for $r >= 3$.
] <rem-scope>

#env("Remark", title: [Thin bases], italic: false)[
  Thinness does not imply a small second moment. In the classical thin bases of Raikov and Stöhr @Rai37 @Sto37 (see also @Cas57 @Sto55 @Nat10), one colour supported on binary digit positions $equiv i modop r$ with $k$ free positions has at least $binom(2r, r)^k$ equal-sum $r$-tuple pairs, all at most $X = r 2^(r k)$ (this set includes $0$). Fixing one free binary digit to $1$ (for $k >= 1$) leaves $k - 1$ free positions and gives at least $binom(2r, r)^(k-1)$ equal-sum $r$-tuple pairs with strictly positive summands. Since $binom(2r, r) > 2^r$, this yields $sum_(n <= X) f_r (n)^2 >>_r X^(1 + c_r)$ with $c_r = (log binom(2r, r)) / (r log 2) - 1 > 0$. Conversely, Cauchy–Schwarz gives $|A(x)|^(2 r) <= r x sum_(n <= r x) f_r (n)^2$, so any basis with second moment $O_r (x log log (10 x))$ satisfies $|A(x)| = O_r (x^(1 slash r) (log log (10 r x))^(1 slash (2 r)))$.
] <rem-RS>

== Numerical verification and literature

An independent Python/NumPy check (`verification/verify_loglog.py`) counts all ordered vector sums, computes the exact one-step conditional mean, accepts random offset maps satisfying the potential inequality with slack factor $2$ ($Z(b) <= 2 thin EE [Z(b)]$), and verifies full mixed coverage of $B_m$ after carry correction at both $m = N^r$ and $m = floor(2 N^r slash 3) + 1$ (@tab-numerics). For compact exact enumeration, the base moduli $5$ and $3$ are smaller than $Q_0 = 2 r + 2$, and the table reports colour $0$ at the final modulus.

#figure(
  placement: auto,
  {
    set text(size: 9.2pt)
    set par(justify: false)
    table(
      columns: (0.8fr, 1.25fr, 1.55fr, 1.55fr, 1.0fr),
      align: (right, left, right, right, right),
      inset: (x: 5pt, y: 3.5pt),
      stroke: (x, y) => (bottom: if y == 0 { 0.7pt } else { 0.35pt + luma(205) }),
      table.header([*Order $r$*], [*Modulus chain*], [*Conditional mean $E_r$*], [*Actual $E_r$*], [*Mixed holes*]),
      [$3$], [$5 -> 25 -> 125$], [$220 thin 960 thin 625$], [$223 thin 030 thin 625$], [$0$],
      [$4$], [$5 -> 25$], [$211 thin 415 thin 625$], [$172 thin 765 thin 625$], [$0$],
      [$4$], [$3 -> 15 -> 75$], [$30 thin 777 thin 934 thin 375$], [$28 thin 460 thin 921 thin 875$], [$0$],
    )
  },
  caption: [Exact integer enumeration of colour $0$ at the final modulus of the multi-scale Vandermonde lift (`verify_loglog.py`, slack factor $2$ in the potential test). Every tested mixed sum at both $m = N^r$ and $m = floor(2 N^r slash 3) + 1$ is covered with zero holes.],
) <tab-numerics>

Comparing with the literature: the probabilistic bases of Erdős–Tetali @ET90 and Táfula @Taf19 and Vu’s thin Waring bases @Vu00 achieve $sum_(n <= x) f_r (n)^2 asymp x (log x)^2$; classical thin bases @Rai37 @Sto37 @Sto55 @Cas57 @Nat10 achieve $|A(x)| asymp x^(1 slash r)$ (and as shown in @rem-RS, the Raikov–Stöhr bases have polynomially large second moments); Ruzsa’s just basis @Ruz90 and refinements @Tan08 @Tan10 @DSZ26 settle $r = 2$; and Pilatte @Pil24 constructs an asymptotic Sidon basis of order $3$. @thm-main brings the upper bound for every $r >= 3$ down to $O_r (x log log (10 x))$, leaving Erdős’s linear-moment problem @Erd80 @EP1192 open for $r >= 3$.

= Formal verification in Lean 4 <sec-lean>

Lean 4.14.0 @Lean with Mathlib revision `4bbdccd` formally verifies @thm-main (real and integer cutoffs, distinct and unordered representation-count bounds, the $C^j x^(j slash r)$ suborder count bound together with $C^j x^(j slash r) slash x -> 0$, and the all-$n >= 0$ variant), @thm-cyclic, every numbered lemma, proposition, and corollary in @sec-energy through @sec-remarks (including general multiplicity $M <= (2 r + 2) Q slash p$ in @prop-step-moment, `IteratedVandermondeLift` provenance in @cor-multiscale from a size-$Q_0$ base set, the general mod-$m$ bound @lem-reduce, the leading $1 +$ in @thm-tree-sharp(i), the direct sharpness bridge on iterated Vandermonde lifts @thm-tree-sharp(iii), and the strict digit-graph bound @prop-strict-graph), and the stated core inequalities and derived bounds of @rem-RS (`raikov_stohr_energy_lower_bound` for the set including $0$, `raikov_stohr_exponent_pos`, `cauchy_schwarz_thinness`, and `thinness_from_loglog_moment`). Note that the Lean proofs of @cor-multiscale and @sec-integers use their own explicit positive witness constants rather than the simplified prose values $C_"low", C_"top", L_0, T$; the positive-summand $>>_r X^(1 + c_r)$ sentence in @rem-RS, the exact-order-$r$ definition itself, the informal discussion in @rem-scope, the heuristic prose in @sec-remarks, and the numerical/literature commentary in Section 6.4 are not separate formalized theorems.

The library comprises 8,912 lines across 11 modules under namespace `Erdos1192` (8,923 lines including the root import file `Erdos1192.lean`; @tab-lean), retaining the v1.0 fixed-radix formalization alongside the new multi-scale proof. Running `#print axioms` on every exported theorem reports only the three standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`, with zero `sorry`, zero custom axioms, and zero `native_decide`.

#figure(
  placement: auto,
  {
    set text(size: 8.2pt)
    set par(justify: false)
    show raw: set text(size: 6.4pt)
    table(
      columns: (0.78fr, 1.12fr, 2.25fr, 1.85fr),
      align: left,
      inset: (x: 4pt, y: 3pt),
      stroke: (x, y) => (bottom: if y == 0 { 0.7pt } else { 0.35pt + luma(205) }),
      table.header([*Paper*], [*Lean module*], [*Key declarations*], [*What Lean verifies*]),
      [@sec-energy], [`Energy`], [`sum_repCount_mul_shift_le`, `energy_biUnion_rpow_le_zmod`, `energy_biUnion_rpow_le_int`],
      [Shift bound (@lem-shift) and $L^(2j)$ union inequality (@lem-union) via discrete Fourier analysis.],
      [@sec-lift], [`PrimeChain`], [`logLog10`, `logLog10_pos`, `exists_prime_chain`],
      [Doubly-exponential prime chain via Bertrand’s postulate (@lem-chain).],
      [@sec-lift], [`VandermondeLift`], [`axis_exact_tiling`, `lift_exact_tiling`, `lift_first_moment_general`, `exists_good_lift_step`, `exists_multiscale_tiling`],
      [Base axes (@lem-axes), exact Vandermonde tiling (@lem-lift-tiling), general-$M$ recurrence (@prop-step-moment), and multi-scale induction (@cor-multiscale).],
      [@sec-cyclic, @sec-integers], [`CyclicTransfer`, `GeneralModTransfer`], [`energy_encode_le`, `energy_mod_le_general`, `cyclic_transfer_from_tiling`, `integer_basis_from_cyclic_family`, `all_nat_basis_variant`],
      [Base-$N$ encoding (@lem-encode), general mod-$m$ reduction (@lem-reduce), carry transfer, dyadic integer transfer, and Sec. 1 corollaries.],
      [@thm-main, @thm-cyclic], [`LogLogTheorem`], [`cyclic_theorem_loglog`, `main_theorem_loglog_real`, `main_theorem_loglog_all_nat`, `main_theorem_loglog_variants`, `thin_basis_suborder_little_o`, `thinness_from_loglog_moment`],
      [Full @thm-cyclic and @thm-main (real/integer cutoffs, distinct/unordered counts, exact order $r$, all-$n >= 0$ variant, and thinness corollary).],
      [@sec-remarks], [`TreeSharpness`, `SharpnessBridge`], [`tree_shell_step_bound_one_add`, `vandermonde_lift_loglog_lower_bound`, `exists_multiscale_tiling_iterated_sharp`, `digitGraph_strict_energy_lower_bound`],
      [All-$r$ Fourier shell bound, $Omega_r (log log N)$ sharpness directly on iterated Vandermonde lifts (@thm-tree-sharp), and strict digit-graph bound (@prop-strict-graph).],
      [@sec-remarks], [`DigitTiling`, `MainTheorem`, `Obstruction`], [`exact_tiling`, `projection_inequality`, `tiling_obstruction`, `raikov_stohr_energy_lower_bound`, `raikov_stohr_exponent_pos`, `cauchy_schwarz_thinness`],
      [Fixed-radix digit graphs, cyclic prime-power tiling obstruction (@lem-projection, @prop-obstruction), and thin-basis bounds (@rem-RS).],
    )
  },
  caption: [Lean 4 + Mathlib formalization in namespace `Erdos1192` (11 modules, 8,912 lines). All modules compile under Lean 4.14.0 with Mathlib `4bbdccd`, zero `sorry`, and only standard axioms.],
) <tab-lean>

*Code and data availability.* The Lean 4 formalization (`lean/`), verification scripts (`verification/`), and paper sources (`paper/`) are included in the companion release repository at #link("https://github.com/xyzzyy/erdos-1192")[`https://github.com/xyzzyy/erdos-1192`].

*Use of AI tools.* Large language model assistants were used during this work to explore candidate constructions, write verification scripts, assist with the Lean 4 formalization, and edit the exposition. Lean 4 formally verifies @thm-main, @thm-cyclic, and all supporting results detailed in @sec-lean using only its standard axioms; the author takes full responsibility for the contents of this paper.

#show bibliography: set text(size: 9.2pt)
#bibliography("refs.bib", style: "ieee")
