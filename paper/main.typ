#set document(
  title: "Additive bases of order r whose representation function has second moment O(x log x)",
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
#let dig = math.op("dig")
#let modop = math.op("mod")

#align(center)[
  #text(16pt, weight: "bold")[Additive bases of order $r$ whose representation\ function has second moment $O(x log x)$]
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
  For a set $A$ of positive integers, let $f_r (n)$ be the number of ordered $r$-tuples of elements of $A$ with sum $n$. Erdős asked whether, for every $r >= 2$, there is a basis $A$ of order $r$ with $sum_(n <= x) f_r (n)^2 << x$. Ruzsa answered this for $r = 2$. For $r >= 3$, the Erdős–Tetali theorem (and its extension by Táfula to ordered sums with repetitions) gives a basis with $f_r (n) asymp log n$, hence a second moment of order $x (log x)^2$. We show that for every fixed $r >= 2$ there is a set $A$ such that every sufficiently large integer is a sum of $r$ distinct elements of $A$, with
  $ sum_(n <= x) f_r (n)^2 = O_r (x log x) quad "and" quad |A inter [1, x]| = O_r (x^(1/r)). $
  The construction is an exact tiling of $(ZZ \/ p^k ZZ)^r$ by $r$ randomly chosen “digit graphs,” transferred to cyclic groups with bounded carries and then to the integers by dyadic translates. We also show that the first-moment bound is sharp for the random digit model and prove a logarithmic energy lower bound for constant-multiplicity tilings of cyclic prime-power groups. Theorems 1–2, every numbered lemma, proposition, and corollary (Lemma 10 in the form used in Proposition 11), and the core inequalities of Remarks 12 and 16 are formally verified in Lean 4 using only its standard axioms.
]

#v(1.5em)
= Introduction

Let $A subset.eq NN = {1, 2, dots}$ and $r >= 2$. Write
$ f_r (n) = f_(r, A) (n) = \#{(a_1, dots, a_r) in A^r : a_1 + dots + a_r = n} $
for the number of _ordered_ representations of $n$ as a sum of $r$ elements of $A$, with repetitions allowed. We call $A$ a _basis of order $r$_ if $f_r (n) > 0$ for every sufficiently large $n$. For such a basis, $sum_(n <= x) f_r (n) >= x - O_A (1)$, so Cauchy–Schwarz gives $sum_(n <= x) f_r (n)^2 >= x - O_A (1)$. A linear second moment is therefore the smallest possible.

Erdős and Rényi @ER60 showed by the probabilistic method that there is a sequence $a_1 < a_2 < dots.c$ with $a_k < c k^r$ and $sum_(n <= x) f_r (n)^2 < C x$. Such a sequence need not be a basis. Erdős (@Erd80, p. 99) wrote: “Probably (10) holds even for a basis of order $r$” (where (10) is the bound $sum_(n <= x) f_r (n)^2 < C x$). This is Problem \#1192 on the Erdős problems website @EP1192.

#block(inset: (left: 1.8em, right: 1.8em, top: 0.35em, bottom: 0.35em))[
  #set par(first-line-indent: 0em)
  *Problem (Erdős).* Is there, for every $r >= 2$, a basis $A$ of order $r$ with $sum_(n <= x) f_r (n)^2 << x$?
]

The problem is a mean-square relative of the Erdős–Turán conjecture, which asks whether the representation function of a basis of order $2$ must be unbounded. Ruzsa @Ruz90 answered the problem for $r = 2$ by constructing a “just basis,” an order-$2$ basis whose representation function is bounded in mean square. Tang @Tan08 @Tan10 gave explicit constants for Ruzsa’s construction, and recent work of Ding, Sun, and Zhao @DSZ26 sharpens the pointwise upper bound for cyclic bases of order $2$.

For $r >= 3$ the problem is open. The natural benchmark is the Erdős–Tetali theorem @ET90: for every $r >= 2$ there is a basis of order $r$ whose representation function into _distinct_ summands is $Theta(log n)$. Táfula’s extension @Taf19 gives the corresponding $Theta(log n)$ benchmark for ordered representations with repetitions permitted, hence $sum_(n <= x) f_r (n)^2 asymp x (log x)^2$. Vu’s thin Waring bases @Vu00 have logarithmic representation functions as well. On the other hand, a basis that is only thin, meaning $|A inter [1, x]| asymp x^(1/r)$, can have a much larger second moment; see @rem-RS.

Our result removes one logarithm.

#env("Theorem")[
  #set enum(numbering: "(i)")
  For every integer $r >= 2$ there is a set $A subset.eq NN$ with the following properties.
  + Every sufficiently large integer is a sum of $r$ distinct elements of $A$.
  + For all $x >= 2$,
    $ sum_(n <= x) f_r (n)^2 <= C_r thin x log x. $
  + $|A inter [1, x]| <= C_r thin x^(1/r)$ for all $x >= 1$.

  Here $C_r$ depends only on $r$.
] <thm-main>

Clearly (ii) also bounds the second moment of the number of unordered representations, and of the number of representations by distinct summands. By (iii), at most $O_r (x^(j/r)) = o(x)$ integers up to $x$ are sums of $j < r$ elements of $A$, so $A$ has exact order $r$. If one wants every $n >= 0$, not just every large $n$, to be a sum of exactly $r$ elements (as in Erdős’s formulation), replace $A$ by $A' = A union {0} union ([1, n_0] inter ZZ)$ for a suitable $n_0$. Applying @lem-union to $A' inter [0, x] = (A inter [1, x]) union ({0} union ([1, n_0] inter ZZ))$ changes the constant in (ii) but not the bound $O_r (x log x)$. Distinctness of the summands is then lost for small $n$.

The main step is a cyclic version, which may be of independent interest. For a finite set $B$ in an abelian group $G$ we write $E_j^G (B)$ for its $j$-fold additive energy; see @sec-energy.

#env("Theorem")[
  For every $r >= 2$ there is $C'_r$ such that for every $m >= 2$ there is $B subset.eq Zm$ with $r B = Zm$, $|B| <= C'_r m^(1/r)$,
  $ E_j^(Zm) (B) <= C'_r m^(j/r) quad (1 <= j < r), quad E_r^(Zm) (B) <= C'_r m log m. $
  Moreover, $B$ is a union of $r$ sets $B^((0)), dots, B^((r-1))$ with $B^((0)) + dots.c + B^((r-1)) = Zm$.
] <thm-cyclic>

Suppose that for every $m = 2^a$ there were $B subset.eq Zm$ with $r B = Zm$ and $E_r^(Zm) (B) <= C m$. Then the argument of @sec-integers would answer the problem affirmatively for this $r$. So @thm-cyclic falls short of what is needed by exactly a factor $log m$.

*Idea of the proof.* Let $p$ be the least prime greater than $r$ and $N = p^k$. We take a random “digit graph” $D subset.eq (ZN)^r$, the graph of $r - 1$ functions $g_a : ZN -> ZN$ whose base-$p$ digit at place $d$ depends only on the digits of the input below place $d$. Its $r$ cyclic coordinate rotations $D_0, dots, D_(r-1)$ tile $(ZN)^r$ exactly: every element has exactly one representation $z_0 + dots.c + z_(r-1)$ with $z_i in D_i$ (@lem-tiling). The digits can be solved for place by place, like a triangular linear system. A first-moment count shows that each of the $k asymp log N$ digit levels contributes $O(N^r)$ to the expected $r$-fold energy (@prop-firstmoment). We then encode $(ZN)^r$ into $ZZ$ by base-$N$ expansion. A bounded number of translates absorbs the carries (@sec-cyclic). Finally a union of dyadic scales gives an integer basis (@sec-integers).

The factor $log m$ is not an artefact of the counting. For the random model, the expected energy really is of order $k N^r$ (@rem-sharp). More structurally, every exact tiling of a cyclic group $ZZ \/ p^L ZZ$ by $r$ sets, even with constant multiplicity, forces one tile to have energy $attach(>>, br: (p, r)) L p^L$ (@prop-obstruction). This suggests that an affirmative answer for $r >= 3$ will require a covering that is genuinely not a tiling. Ruzsa’s basis does this for $r = 2$. @sec-remarks says precisely what is and is not proved.

To our knowledge, no previous construction for $r >= 3$ improves on the $O_r (x (log x)^2)$ second-moment bound of Erdős and Tetali; see @sec-remarks for a comparison with related constructions. The improvement saves one logarithm and leaves Erdős’s problem open for $r >= 3$. Lean 4 formally verifies @thm-main, @thm-cyclic, every numbered lemma, proposition, and corollary (@lem-reduce in the form used in @prop-cyclic), and the core inequalities of @rem-sharp and @rem-RS using only its standard axioms (@sec-lean).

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

#proof() Let $mu$ be Lebesgue measure on $[0, 1)$ if $G = ZZ$, and the uniform probability measure on ${0, 1/m, dots, (m-1)/m}$ if $G = Zm$. Put $P_D (theta) = sum_(a in D) e^(2 pi i a theta)$. Then $|P_D|^(2j) = sum_(t, t') R_(j, D) (t) R_(j, D) (t') e^(2 pi i (t - t') theta)$, and orthogonality gives $E_j (D) = norm(P_D)_(L^(2j) (mu))^(2j)$. Assign each element of the union to the first $D_i$ containing it. This gives disjoint $D'_i subset.eq D_i$ with $P_(union D_i) = sum_i P_(D'_i)$. Minkowski’s inequality in $L^(2j) (mu)$ and monotonicity of energy give @eq-union. #qed

= The digit-graph tiling of $(ZZ \/ p^k ZZ)^r$ <sec-tiling>

Fix $r >= 2$ and let $p$ be the least prime with $p > r$. Let $k >= 1$, $N = p^k$, and $G = (ZN)^r$. Coordinates are indexed by $ZZ \/ r ZZ$. We identify $ZN$ with ${0, 1, dots, N - 1}$ and write $dig_d (y) in {0, dots, p - 1}$ for the base-$p$ digit of $y$ at place $d$.

#env("Definition", title: [Digit graphs], italic: false)[
  Let $U = (U_(a, d, v))$ be an array of digits in ${0, dots, p - 1}$, indexed by $1 <= a <= r - 1$, $1 <= d <= k - 1$, and $0 <= v < p^d$. Define
  $ g_a (t) = sum_(d=1)^(k-1) p^d thin U_(a, d, thin t modop p^d) quad (0 <= t < N), $
  $ D = D(U) = {(t, g_1 (t), dots, g_(r-1) (t)) : 0 <= t < N} subset.eq G, $
  and for $i in ZZ \/ r ZZ$ let $D_i$ be the image of $D$ under the coordinate rotation $(y_c)_c |-> (y_(c-i))_c$. So $D_i$ has the free parameter $t$ in coordinate $i$ and $g_a (t)$ in coordinate $i + a$.
] <def-digit>

The key property is that $dig_d (g_a (t))$ depends only on $t modop p^d$, i.e., on the digits of $t$ at places $< d$, and $dig_0 (g_a (t)) = 0$.

#env("Lemma", title: [Exact tiling])[
  For every digit array $U$, the addition map $D_0 times D_1 times dots.c times D_(r-1) -> G$ is a bijection.
] <lem-tiling>

#proof() We show that every $z in G$ has exactly one preimage. Write the $i$-th summand as $w^((i)) in D_i$, with free parameter $t_i$. In coordinate $c$ the integer sum is
$ S_c = t_c + sum_(i != c) g_(c-i) (t_i), $
where $c - i$ is reduced modulo $r$ to ${1, dots, r - 1}$, and we need $S_c equiv z_c modop N$ for all $c$. Since $dig_(d') (g_a (t))$ depends only on $t modop p^(d')$, the residue $S_c modop p^d$ depends only on $t_0 modop p^d, dots, t_(r-1) modop p^d$. We show by induction on $d = 0, 1, dots, k$ that there is exactly one tuple of residues $(t_i modop p^d)_i$ with $S_c equiv z_c modop p^d$ for all $c$. The case $d = 0$ is trivial. Let $d <= k - 1$, and fix the unique residues $t_i modop p^d$ given by the induction hypothesis. Any solution modulo $p^(d+1)$ reduces to them. Each $g_(c-i) (t_i) modop p^(d+1)$ is then already determined. So the condition $S_c equiv z_c modop p^(d+1)$ reads
$ t_c equiv z_c - sum_(i != c) g_(c-i) (t_i) quad (modop p^(d+1)), $
where the right-hand side is known. By the induction hypothesis this congruence holds modulo $p^d$. So it determines exactly one value of $dig_d (t_c)$, independently for each $c$. At $d = k$ we obtain exactly one solution. #qed

= The first-moment energy bound <sec-firstmoment>

Now let the $U_(a, d, v)$ be independent and uniform on ${0, dots, p - 1}$.

#env("Proposition")[
  For $1 <= j <= r$,
  $ EE thin E_j^G (D) <= j! thin N^j + j! thin p^(r-1) N^(2j - r) sum_(s=0)^(k-1) p^((r-j) s) <= H_j, $
  where
  $ H_j = j! (1 + p^(r-1)/(p^(r-j) - 1)) N^j quad (j < r), quad H_r = r! thin (1 + k p^(r-1)) N^r. $
] <prop-firstmoment>

#proof() $E_j^G (D)$ counts pairs $(bold(t), bold(u)) in (ZN)^j times (ZN)^j$ with $sum_b (t_b, g_1 (t_b), dots) = sum_b (u_b, g_1 (u_b), dots)$ in $G$. The first coordinate forces $sum_b t_b equiv sum_b u_b modop N$. For such a pair let $s = s(bold(t), bold(u)) in {0, dots, k}$ be the largest $s$ such that the multisets ${t_b modop p^s}$ and ${u_b modop p^s}$ coincide. Equality modulo $p^s$ implies equality modulo $p^(s')$ for all $s' <= s$, and $s >= 0$ always holds.

_Counting pairs._ The number of pairs with $sum t_b equiv sum u_b modop N$ whose multisets agree modulo $p^s$ is at most
#set math.equation(numbering: "(1)")
$ j! thin N^j thin (N / p^s)^(j-1). $ <eq-count>
#set math.equation(numbering: none)
Indeed, choose $bold(t)$ ($N^j$ ways) and a permutation $pi$ with $u_b equiv t_(pi(b)) modop p^s$ ($j!$ ways). Then choose $u_1, dots, u_(j-1)$ in their residue classes ($N / p^s$ ways each). The congruence $sum u_b equiv sum t_b modop N$ leaves at most one choice of $u_j$.

_Agreement probability._ If $s = k$, the multisets agree in $ZN$ and the two vector sums are equal. Suppose $s < k$ and fix $a in {1, dots, r - 1}$. For $1 <= d <= k - 1$ and $0 <= v < p^d$ let
$ c_(d, v) = \#{b : t_b equiv v (p^d)} - \#{b : u_b equiv v (p^d)} in [-j, j]. $
Then, as integers,
$ sum_b g_a (t_b) - sum_b g_a (u_b) = sum_(d=1)^(k-1) p^d X_d, quad X_d = sum_v c_(d, v) U_(a, d, v). $
For $d <= s$ all $c_(d, v)$ vanish, so $X_d = 0$. For each $d$ with $s < d <= k - 1$, some $c_(d, v) != 0$, since otherwise the multisets would agree modulo $p^d$ and hence modulo $p^(s+1)$. Since $0 < |c_(d, v)| <= j <= r < p$, this coefficient is invertible modulo $p$. Now $sum_(d=1)^(k-1) p^d X_d equiv 0 modop p^k$ holds if and only if, for every $d = 1, dots, k - 1$, the partial sum $sum_(d' <= d) p^(d') X_(d')$ vanishes modulo $p^(d+1)$. For $d <= s$ this holds identically; in particular, if $s = k - 1$ (including the case $k = 1$, $s = 0$), coordinate $a$ agrees with probability $1 = p^(-(k - 1 - s))$. For $s < d <= k - 1$, condition on all variables at places $< d$, and suppose the partial sum up to $d - 1$ equals $p^d beta$ with $beta in ZZ$. Then the condition at place $d$ reads $beta + X_d equiv 0 modop p$. Conditional on everything except one variable $U_(a, d, v)$ with $c_(d, v) != 0$, this has exactly one solution among $p$ values. Hence coordinate $a$ agrees with probability exactly $p^(-(k - 1 - s))$. Different $a$ use disjoint sets of variables, so all $r - 1$ coordinates agree with probability $p^(-(r - 1)(k - 1 - s))$.

_Summing._ Combining with @eq-count,
$ EE thin E_j^G (D) &<= j! N^j + sum_(s=0)^(k-1) j! N^j (N / p^s)^(j-1) p^(-(r-1)(k-1-s)) \
&= j! N^j + j! thin p^(r-1) N^(2j - r) sum_(s=0)^(k-1) p^((r-j) s), $
using $p^(-(r-1) k) = N^(-(r-1))$. For $j < r$ the geometric sum is at most $N^(r-j) / (p^(r-j) - 1)$. For $j = r$ it equals $k$. #qed

#env("Corollary")[
  There is a digit array $U$ with $E_j^G (D(U)) <= 2 r H_j$ for every $1 <= j <= r$. For such $U$ and every $i$, $E_j^G (D_i) = E_j^G (D)$.
] <cor-goodD>

#proof() By Markov’s inequality each of the $r$ events $E_j^G (D) > 2 r H_j$ has probability at most $1/(2r)$, so with probability at least $1/2$ none occurs. Rotations are automorphisms of $G$. #qed

For each $k$, fix an array $U$ as in @cor-goodD and set $D = D(U)$.

= Transfer to $ZZ \/ m ZZ$ with carry translates <sec-cyclic>

Encode $G$ in the integers by
$ phi(z) = sum_(c=0)^(r-1) z_c N^c in [0, N^r - 1], $
using the representatives $z_c in {0, dots, N - 1}$. The map $phi$ is a bijection $G -> [0, N^r - 1] inter ZZ$.

#env("Lemma", title: [Encoding])[
  For every $F subset.eq G$ and $1 <= j <= r$,
  $ E_j^ZZ (phi(F)) <= (2j - 1)^(r-1) E_j^G (F). $
] <lem-encode>

#proof() Consider two $j$-tuples $bold(x), bold(y) in F^j$ with $sum_b phi(x^((b))) = sum_b phi(y^((b)))$. Let $Delta_c = sum_b x_c^((b)) - sum_b y_c^((b))$ be the difference of the integer coordinate sums. Then $|Delta_c| <= j(N - 1)$ and $sum_c Delta_c N^c = 0$. Set $h_(-1) = 0$. By induction on $c$, we define integers $h_c$ ($0 <= c <= r - 2$) with $Delta_c + h_(c-1) = N h_c$ and $sum_(c' >= c+1) Delta_(c') N^(c' - c - 1) + h_c = 0$. Indeed, reducing the identity $sum_(c' >= c) Delta_(c') N^(c' - c) + h_(c-1) = 0$ modulo $N$ shows that $N divides Delta_c + h_(c-1)$, and dividing by $N$ gives the next identity. At the end, $Delta_(r-1) + h_(r-2) = 0$. If $|h_(c-1)| <= j - 1$, then $N |h_c| <= j(N - 1) + j - 1 = j N - 1$, so $|h_c| <= j - 1$. In $G$ we therefore have
$ sum_b x^((b)) - sum_b y^((b)) = (0, -h_0, -h_1, dots, -h_(r-2)) modop N, $
which takes at most $(2j - 1)^(r-1)$ values. For each value $w$, the number of pairs $(bold(x), bold(y))$ with this difference is at most $E_j^G (F)$ by @lem-shift. Since $phi$ is injective, pairs in $phi(F)$ correspond to pairs in $F$. #qed

#env("Lemma", title: [Reduction modulo $m$])[
  Let $m >= 2$, $M >= 1$, $S subset.eq [0, M - 1] inter ZZ$, and $1 <= j <= r$. Then
  $ E_j^(Zm) (S modop m) <= (2 floor((j(M - 1))/m) + 1) E_j^ZZ (S). $
] <lem-reduce>

#proof() Choose $S' subset.eq S$ containing exactly one element of each residue class represented by $S$. Pairs of $j$-tuples counted by $E_j^(Zm) (S modop m)$ lift injectively to pairs of $j$-tuples from $S'$ whose integer sums differ by $q m$ with $|q| <= j(M - 1)/m$. For each such $q$, apply @lem-shift in $ZZ$, and use $E_j^ZZ (S') <= E_j^ZZ (S)$. #qed

#env("Proposition")[
  Let $m >= 2$ and let $k >= 1$ be least with $p^(r k) >= m$. Put $N = p^k$, so that $m <= N^r < p^r m$ and $k <= 1 + (log m)/(r log p)$. Define
  #set math.equation(numbering: "(1)")
  $ B_m^((i)) = union.big_(c=0)^(r-1) (phi(D_i) - c N^(i+1)) modop m, quad B_m = union.big_(i=0)^(r-1) B_m^((i)) subset.eq Zm. $ <eq-Bm>
  #set math.equation(numbering: none)
  Then $B_m^((0)) + dots.c + B_m^((r-1)) = Zm$, $|B_m| <= r^2 N < r^2 p thin m^(1/r)$, and for $1 <= j <= r$,
  #set math.equation(numbering: "(1)")
  $ E_j^(Zm) (B_m) <= W_j H_j, quad W_j = 2 r dot r^(4j) (2j - 1)^(r-1) (1 + 2 j p^r). $ <eq-cyclic-energy>
  #set math.equation(numbering: none)
  Consequently $E_j^(Zm) (B_m) <= V_j m^(j/r)$ for $j < r$ and $E_r^(Zm) (B_m) <= V_r m log m$, where
  $ V_j &= W_j thin j! thin p^j (1 + p^(r-1)/(p^(r-j) - 1)) quad (1 <= j < r), \
    V_r &= W_r thin r! thin p^r ((1 + p^(r-1))/(log 2) + p^(r-1)/(r log p)). $
] <prop-cyclic>

#proof() _Coverage._ Let $b in {0, dots, m - 1}$. Since $m <= N^r$, $b = phi(z)$ for a unique $z in G$. By @lem-tiling there are $w^((i)) in D_i$ with $sum_i w^((i)) = z$ in $G$. In each coordinate $c$ the integer sum $sum_i w_c^((i))$ lies in $[0, r(N - 1)]$, so it equals $z_c + kappa_c N$ with $0 <= kappa_c <= r - 1$. Hence, as integers,
$ sum_(i=0)^(r-1) phi(w^((i))) = sum_c (z_c + kappa_c N) N^c = b + sum_(c=0)^(r-1) kappa_c N^(c+1). $
Attach the carry of coordinate $c$ to colour $i = c$. The elements $phi(w^((i))) - kappa_i N^(i+1) in phi(D_i) - kappa_i N^(i+1)$, $0 <= i <= r - 1$, sum to $b$ in $ZZ$, hence modulo $m$. The top carry $kappa_(r-1) N^r$ must be removed as well, because $m divides.not N^r$ in general.

_Size._ $|B_m| <= r^2 |D| = r^2 N$ and $N^r < p^r m$.

_Energy._ Each of the $r^2$ pieces in @eq-Bm is a translate of $phi(D_i) modop m$, with $phi(D_i) subset.eq [0, N^r - 1]$. By @lem-reduce with $M = N^r < p^r m$, then @lem-encode and @cor-goodD,
$ E_j^(Zm) (phi(D_i) modop m) <= (1 + 2 j p^r) (2j - 1)^(r-1) dot 2 r H_j. $
@lem-union with $h = r^2$ gives @eq-cyclic-energy. For $j < r$, use $N^j < p^j m^(j/r)$. For $j = r$, use $N^r < p^r m$, $k <= 1 + (log m)/(r log p)$, and $1 <= (log m)/(log 2)$. #qed

@prop-cyclic proves @thm-cyclic with $B = B_m$.

= The integer basis <sec-integers>

For $m >= 2$ let $C_m subset.eq {0, dots, m - 1}$ be the set of least nonnegative representatives of $B_m$, and $C_m^((i))$ that of $B_m^((i))$. An equality of integer sums from $C_m$ is also an equality modulo $m$, and $C_m -> B_m$ is a bijection. Hence
#set math.equation(numbering: "(1)")
$ E_j^ZZ (C_m) <= E_j^(Zm) (B_m). $ <eq-Cm>
#set math.equation(numbering: none)
Set
$ S_0 = (r(r + 1))/2, quad L = S_0 + r - 1, quad T = r + 2L - 1 - S_0, $
$ A_m = union.big_(ell=1)^T (C_m + ell m), quad A = union.big_(a >= 1) A_(2^a). $

#proof(title: [of @thm-main]) _Coverage by distinct summands._ Every integer $n >= 2L$ lies in $[L m, 2 L m)$ for some $m = 2^a$, $a >= 1$. Write $n = t m + b$ with $0 <= b < m$, so $L <= t <= 2L - 1$. By @prop-cyclic there are $c_1 in C_m^((0)), dots, c_r in C_m^((r-1))$ with $sum_(i=1)^r c_i equiv b modop m$. Since $0 <= sum_(i=1)^r c_i <= r(m - 1)$, we have $sum_(i=1)^r c_i = b + q m$ with $0 <= q <= r - 1$, and so $S_0 <= t - q <= 2L - 1$. Take the shifts $ell_i = i$ for $1 <= i <= r - 1$ and $ell_r = r + (t - q - S_0)$. These are distinct integers in $[1, T]$, and $sum_(i=1)^r ell_i = binom(r, 2) + r + t - q - S_0 = t - q$. The elements $c_i + ell_i m in A_m$ ($1 <= i <= r$) lie in the disjoint intervals $[ell_i m, (ell_i + 1) m)$, so they are distinct. Their sum is $b + q m + (t - q) m = n$.

_Energy and density._ Let $x >= 2$ and $J = floor(log_2 x)$. Every element of $A_(2^a)$ is at least $2^a$, so $A(x) subset.eq union.big_(a=1)^J union.big_(ell=1)^T (C_(2^a) + ell 2^a)$. Put $w_j (x) = 1$ for $j < r$ and $w_r (x) = log x$. By @eq-Cm and @prop-cyclic, $E_j^ZZ (C_(2^a)) <= V_j 2^((a j) / r) w_j (x)$ for $a <= J$. @lem-union and translation invariance give
$ E_j^ZZ (A(x))^(1/(2j)) &<= T thin V_j^(1/(2j)) w_j (x)^(1/(2j)) sum_(a=1)^J 2^(a/(2r)) \
  &<= (T thin V_j^(1/(2j)))/(1 - 2^(-1/(2r))) thin w_j (x)^(1/(2j)) x^(1/(2r)). $
With $j = r$ and @eq-moment-energy,
$ sum_(n <= x) f_r (n)^2 <= V_r (T / (1 - 2^(-1/(2r))))^(2r) x log x. $
With $j = 1$ we get $|A(x)| = E_1^ZZ (A(x)) <= V_1 (T / (1 - 2^(-1/(2r))))^2 x^(1/r)$ for all $x >= 2$. For $1 <= x < 2$ we have $A(x) = emptyset$ since $min A >= 2$. Taking $C_r = max(V_r (T / (1 - 2^(-1/(2r))))^(2r), thin V_1 (T / (1 - 2^(-1/(2r))))^2)$ completes the proof. #qed

= Remarks: why the method stops at $x log x$ <sec-remarks>

== The random model is sharp

#env("Remark", italic: false)[
  The first-moment bound of @prop-firstmoment is sharp for $j = r$: if $k >= 3$ then $EE thin E_r^G (D) >= 1/4 (k - 2) p^(r-1) N^r$. Fix $s$ with $2 <= s <= k - 1$, so that $p^s > r^2$. At least $N^r (1 - binom(r, 2) p^(-s)) >= N^r / 2$ tuples $bold(t)$ have pairwise distinct residues modulo $p^s$. For each such $bold(t)$, choose $u_b in [0, N)$ satisfying $u_b equiv t_b + p^s v_b modop N$ with $0 <= v_b < N / p^s$ free for $b < r$. Then $u_r$ is fixed by the sum condition and lies in the right class modulo $p^s$ automatically. Since the residues are distinct, the multisets agree modulo $p^(s+1)$ only if $p divides v_b$ for all $b < r$, which excludes a fraction $p^(-(r-1)) <= 1/2$. This gives at least $1/4 N^r (N / p^s)^(r-1)$ pairs with $s(bold(t), bold(u)) = s$. The proof of @prop-firstmoment shows that each such pair is an energy pair with probability exactly $p^(-(r-1)(k-1-s))$. So level $s$ contributes at least $1/4 p^(r-1) N^r$. Thus a first-moment argument over uniformly random digits cannot do better. This statement concerns $E_r^G (D)$ in $G$. We have not proved a matching lower bound for $E_r^(Zm) (B_m)$, although the numerics in @subsec-numerics are consistent with growth like $m log m$.
] <rem-sharp>

== Tilings of cyclic $p$-groups

The next proposition explains why exact tilings cannot give a linear bound, at least in cyclic groups of prime-power order. For $A subset.eq ZZ \/ p^L ZZ$ and $0 <= j <= L$, let $pi_j : ZZ \/ p^L ZZ -> ZZ \/ p^j ZZ$ be reduction, and define the _collision support_
$ P_j (A) = (|A|^2) / (sum_(y in ZZ \/ p^j ZZ) |A inter pi_j^(-1) (y)|^2). $
So $P_0 (A) = 1$, $P_L (A) = |A|$, and $P_(j-1) (A) <= P_j (A)$, since refining a partition can only decrease a sum of squares.

#env("Lemma", title: [Projection inequality])[
  For every prime $p$, every $L >= 0$, every $r >= 2$, and every nonempty $A subset.eq ZZ \/ p^L ZZ$,
  $ (E_r (A)) / p^L >= (1 - p^(-(r-1)/r))^r ((|A|^r) / p^L)^2 sum_(j=0)^L p^j / (P_j (A)^r). $
] <lem-projection>

#proof() Write $e(t) = e^(2 pi i t)$ and $hat(1_A) (xi) = sum_(a in A) e((a xi) / p^L)$, so $E_r (A) = p^(-L) sum_xi |hat(1_A) (xi)|^(2r)$. Let $Lambda_j$ be the set of frequencies of order dividing $p^j$, and $S_j = Lambda_j without Lambda_(j-1)$, with $S_0 = {0}$. Then $|S_j| <= p^j$. Parseval on $ZZ \/ p^j ZZ$ gives the exact identity $sum_(xi in Lambda_j) |hat(1_A) (xi)|^2 = |A|^2 thin ell_j$ with $ell_j = p^j / (P_j (A))$. Hölder’s inequality on each shell gives
$ sum_(xi in S_j) |hat(1_A) (xi)|^(2r) &>= |S_j|^(1 - r) (sum_(xi in S_j) |hat(1_A) (xi)|^2)^r \
  &>= |A|^(2r) (p^(-j(r-1)/r) (ell_j - ell_(j-1)))^r, $
with $ell_(-1) = 0$. Put $y_j = p^(-j(r-1)/r) ell_j = p^(j/r) / (P_j (A))$, $rho = p^(-(r-1)/r)$, and $z_j = y_j - rho y_(j-1) >= 0$. Then $y_j = sum_(i <= j) rho^(j - i) z_i$. Young’s inequality gives $norm(y)_(ell^r) <= (1 - rho)^(-1) norm(z)_(ell^r)$, so $sum_j z_j^r >= (1 - rho)^r sum_j y_j^r$, and $y_j^r = p^j / (P_j (A)^r)$. #qed

#env("Proposition", title: [Constant-multiplicity tiling obstruction])[
  Let $p$ be prime, $L >= 1$, $r >= 2$, $lambda >= 1$, and let $A_1, dots, A_r subset.eq ZZ \/ p^L ZZ$ satisfy $1_(A_1) * dots.c * 1_(A_r) equiv lambda$ on $ZZ \/ p^L ZZ$. Then
  $ 1/r sum_(i=1)^r (E_r (A_i)) / p^L >= (1 - p^(-(r-1)/r))^r thin lambda thin (L + 1). $
  In particular, if $B supset.eq A_1 union dots.c union A_r$, then $E_r (B) >= (1 - p^(-(r-1)/r))^r lambda (L + 1) p^L attach(>>, br: (p, r)) m log m$ with $m = p^L$.
] <prop-obstruction>

#proof() Write $A_i (x) = sum_(a in A_i) x^a$ with representatives in $[0, p^L)$. The tiling hypothesis says $product_i A_i (x) equiv lambda (1 + x + dots.c + x^(p^L - 1)) modop (x^(p^L) - 1)$. So for each $1 <= j <= L$ the cyclotomic polynomial $Phi_(p^j)$ divides $product_i A_i$. Since $Phi_(p^j)$ is irreducible, it divides some $A_(i(j))$. Since $Phi_(p^j) (x) = sum_(t < p) x^(t p^(j-1))$, this happens exactly when, over each class modulo $p^(j-1)$, the $p$ classes modulo $p^j$ contain equally many elements of $A_(i(j))$. That gives $P_j (A_(i(j))) = p thin P_(j-1) (A_(i(j)))$, while $P_j (A_i) >= P_(j-1) (A_i)$ for the other $i$. So the ratios $rho.alt_j = (product_i P_j (A_i)) / (product_i P_(j-1) (A_i))$ satisfy $rho.alt_j >= p$. Also $product_(j=1)^L rho.alt_j = product_i |A_i| = lambda p^L$. Hence $Delta_j := p^(-j) product_i P_j (A_i) = product_(t <= j) (rho.alt_t / p) <= lambda$ for every $j$. By @lem-projection and the AM–GM inequality across the $r$ sets,
$ 1/r sum_(i=1)^r (E_r (A_i)) / p^L &>= (1 - rho)^r sum_(j=0)^L (product_(i=1)^r (|A_i|^(2r)) / p^(2L) dot p^j / (P_j (A_i)^r))^(1/r) \
  &= (1 - rho)^r sum_(j=0)^L (lambda^2) / Delta_j >= (1 - rho)^r lambda (L + 1). $
The last claim follows from monotonicity of energy. #qed

#env("Remark", title: [What is and is not proved], italic: false)[
  #set enum(numbering: "(a)")
  @lem-projection and @prop-obstruction are proved above in full. They show that no basis of $ZZ \/ p^L ZZ$ that _contains_ an exact, or constant-multiplicity, $r$-fold tiling can have $E_r = O(p^L)$. The following are _not_ proved here.
  + The construction of @sec-cyclic does not literally fall under @prop-obstruction. Its tiling lives in the non-cyclic group $(ZN)^r$ and is transported to $Zm$ by carry translates, and $m$ need not be a prime power. In $(ZN)^r$ the zero set of a single $hat(1_(D_i))$ need not be a union of full shells, so the cyclotomic argument does not transfer directly. We do not have a proof that $E_r^(Zm) (B_m) >> m log m$ for our sets. @rem-sharp gives this only for the random model in $G$.
  + There is no stability version. A basis is a covering, not a tiling. Adding an element to a tiling destroys constant multiplicity, so the hypothesis of @prop-obstruction fails; the proposition says nothing about bases whose representation function is merely bounded below. Indeed, for $r = 2$ the proposition applies to exact tilings, yet Ruzsa’s just basis @Ruz90 gives cyclic bases with linear energy. The obstruction is a statement about tilings, not about the problem.

  In short, @prop-obstruction explains why constant-multiplicity tilings of cyclic prime-power groups lose a factor $log m$. It does not rule out an affirmative answer to the problem for $r >= 3$, which would require a covering of $Zm$ that does not contain such a tiling (for instance, with varying but square-integrable multiplicities, as in Ruzsa’s construction).
] <rem-scope>

#env("Remark", title: [Thin bases], italic: false)[
  Thinness does not imply a small second moment. In the classical thin bases of Raikov and Stöhr @Rai37 @Sto37 (see also @Cas57 @Sto55 @Nat10), the $i$-th colour consists of the integers whose binary digits are supported on positions $equiv i modop r$. With $k$ free positions, every position can independently carry equal digit sums on both sides of an $r$-term equation, so one colour alone has at least $binom(2r, r)^k$ pairs of ordered $r$-tuples with equal sums, all at most $X = r 2^(r k)$ (omitting $0$ affects only a negligible fraction of pairs). Since $binom(2r, r) > 2^r$, this gives $sum_(n <= X) f_r (n)^2 attach(>>, br: r) X^(1 + c_r)$ along these scales, where $c_r = (log binom(2r, r)) / (r log 2) - 1 > 0$. Conversely, by Cauchy–Schwarz, $sum_(n <= r x) f_r (n)^2 >= (|A(x)|^(2r)) / (r x)$, so any basis with second moment $O_r (x log x)$ satisfies $|A(x)| = O_r (x^(1/r) (log x)^(1/(2r)))$.
] <rem-RS>

== Numerical check <subsec-numerics>

An independent Python/NumPy implementation (`verification/verify.py`) generates random digit tables with fixed seeds ($1192, 1193, 1194$), enumerates every mixed tuple in exact integer arithmetic to verify @lem-tiling, forms $B_m$, checks $r B_m = Zm$, and computes $E_r^(Zm) (B_m)$ by FFT (with rounding error below $5 dot 10^(-10)$ and exact integer convolution cross-checks at depths $k = 1, 2$). @tab-numerics summarizes the results for $p = 5$ and $m = 5^(r k - 1)$.

#figure(
  placement: auto,
  {
    set text(size: 9.2pt)
    set par(justify: false)
    table(
      columns: (0.6fr, 0.6fr, 1.3fr, 1.5fr, 1.5fr),
      align: (right, right, right, right, right),
      inset: (x: 6pt, y: 3.5pt),
      stroke: (x, y) => (bottom: if y == 0 { 0.7pt } else { 0.35pt + luma(205) }),
      table.header([*Order $r$*], [*Depth $k$*], [*Modulus $m$*], [*$E_r / m$*], [*$E_r / (m log m)$*]),
      [$3$], [$1$], [$25$], [$3.88 dot 10^4$], [$1.21 dot 10^4$],
      [$3$], [$2$], [$3 thin 125$], [$[1.55, 1.69] dot 10^6$], [$[1.93, 2.10] dot 10^5$],
      [$3$], [$3$], [$390 thin 625$], [$[2.43, 2.87] dot 10^6$], [$[1.89, 2.23] dot 10^5$],
      [$3$], [$4$], [$48 thin 828 thin 125$], [$[2.93, 3.41] dot 10^6$], [$[1.66, 1.92] dot 10^5$],
      [$4$], [$1$], [$125$], [$2.28 dot 10^8$], [$4.73 dot 10^7$],
      [$4$], [$2$], [$78 thin 125$], [$[1.43, 1.60] dot 10^10$], [$[1.27, 1.42] dot 10^9$],
      [$4$], [$3$], [$48 thin 828 thin 125$], [$[1.64, 1.66] dot 10^10$], [$[9.27, 9.40] dot 10^8$],
    )
  },
  caption: [Measured ordered cyclic energy $E_r^(Zm) (B_m)$ over three random digit tables (seeds $1192, 1193, 1194$) with $p = 5$ and $m = 5^(r k - 1)$. Depth $k = 1$ has no random digits.],
) <tab-numerics>

At order $r = 3$, $E_3 / m$ grows across depths $2$ through $4$, while $E_3 / (m log m)$ stays within $[1.66, 2.23] dot 10^5$, consistent with growth of order $m log m$. Two additional checks at dyadic moduli not dividing $N^r$—namely $m = 32 thin 768$ at $r = 3, k = 3$ and $m = 4 thin 096$ at $r = 4, k = 2$—confirmed full coverage with minimum cyclic representation counts $35 thin 316$ and $5 thin 183 thin 536$, respectively.

== Related literature

We briefly compare @thm-main with related constructions of thin and economical bases. The probabilistic bases of Erdős and Tetali @ET90 and Táfula @Taf19, as well as Vu’s thin Waring bases @Vu00, have representation functions of order $log n$ and hence second moments of order $x (log x)^2$. Classical thin bases @Rai37 @Sto37 @Sto55 @Cas57 @Nat10 achieve $|A(x)| asymp x^(1/r)$ but can have polynomially large second moments (@rem-RS). Ruzsa’s just basis @Ruz90, its quantitative refinements @Tan08 @Tan10, and recent bounds on the cyclic Ruzsa number @DSZ26 address order $r = 2$. Pilatte’s theorem @Pil24 constructs an asymptotic Sidon basis of order $3$, addressing a different representation problem rather than the $r$-fold second moment. To our knowledge, no earlier construction for $r >= 3$ achieves $sum_(n <= x) f_r (n)^2 = o(x (log x)^2)$, and Erdős’s problem @Erd80 @EP1192 remains open for $r >= 3$.

= Formal verification in Lean 4 <sec-lean>

Lean 4.14.0 @Lean with Mathlib revision `4bbdccd` formally verifies @thm-main (for all real $x >= 2$ and $x >= 1$, via `main_theorem_real`), @thm-cyclic (including the $r$-color mixed-coverage decomposition in $Zm$, via `cyclic_theorem`), every numbered lemma, proposition, and corollary in @sec-energy through @sec-integers (@lem-reduce in the form $M = N^r < p^r m$ with factor $1 + 2 j p^r$ used in @prop-cyclic), and the core inequalities of @rem-sharp, @lem-projection, @prop-obstruction, and @rem-RS in @sec-remarks. (In `Obstruction`, `first_moment_lower_bound` is proved via a Fourier-box argument that actually gives the lower bound for every digit table $U$, hence on average.) The proof is organized into five modules under namespace `Erdos1192` (@tab-lean). Running `#print axioms` on every top-level theorem reports only the three standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`, with no `sorry`, no custom axioms, and no `native_decide`.

#figure(
  placement: auto,
  {
    set text(size: 9.2pt)
    set par(justify: false)
    show raw: set text(size: 7.6pt)
    table(
      columns: (0.85fr, 1.05fr, 1.9fr, 2.05fr),
      align: left,
      inset: (x: 5pt, y: 3.5pt),
      stroke: (x, y) => (bottom: if y == 0 { 0.7pt } else { 0.35pt + luma(205) }),
      table.header([*Paper*], [*Lean module*], [*Key declarations*], [*What Lean verifies*]),
      [@sec-energy], [`Energy`], [`sum_repCount_mul_shift_le`, `energy_biUnion_rpow_le_zmod`, `energy_biUnion_rpow_le_int`],
      [Shift bound (@lem-shift) and $L^(2j)$ union inequality (@lem-union) via discrete Fourier analysis.],
      [@sec-tiling, @sec-firstmoment], [`DigitTiling`], [`exact_tiling`, `first_moment_bound`, `exists_good_digit_table`],
      [Exact mixed tiling of $(ZZ \/ p^k ZZ)^r$ (@lem-tiling), first-moment energy bound (@prop-firstmoment), and Markov selection (@cor-goodD).],
      [@sec-cyclic, @thm-cyclic], [`CyclicTransfer`], [`energy_encode_le`, `energy_mod_le`, `exists_cyclic_basis_reps`, `cyclic_theorem`],
      [Base-$N$ encoding (@lem-encode), reduction mod $m$, canonical representatives $C_m$, and @thm-cyclic with $r$-color mixed coverage in $Zm$.],
      [@sec-integers, @thm-main], [`MainTheorem`], [`repCountSet`, `main_theorem`, `main_theorem_real`],
      [Dyadic integer basis with distinct-summand coverage for $n >= 2L$, second moment $O_r (x log x)$ ($x >= 2$), and density $O_r (x^(1/r))$ ($x >= 1$).],
      [@sec-remarks], [`Obstruction`], [`first_moment_lower_bound`, `projection_inequality`, `tiling_obstruction`, `raikov_stohr_energy_lower_bound`, `cauchy_schwarz_thinness`],
      [Random-model sharpness (@rem-sharp), projection inequality (@lem-projection), constant-multiplicity tiling obstruction (@prop-obstruction), and thin-basis bounds (@rem-RS).],
    )
  },
  caption: [Lean 4 + Mathlib formalization in namespace `Erdos1192`. All five modules compile under Lean 4.14.0 with Mathlib `4bbdccd`, zero `sorry`, and only standard axioms.],
) <tab-lean>

*Code and data availability.* The Lean 4 formalization (`lean/`), independent Python/NumPy verification script (`verification/verify.py`), and paper sources (`paper/`) are included in the companion release repository at #link("https://github.com/xyzzyy/erdos-1192")[`https://github.com/xyzzyy/erdos-1192`].

*Use of AI tools.* Large language model assistants were used during this work to explore candidate constructions, write verification scripts, assist with the Lean 4 formalization, and edit the exposition. Lean 4 formally verifies @thm-main, @thm-cyclic, and the supporting results detailed in @sec-lean using only its standard axioms, and the independent Python script cross-checks the finite tiling and cyclic energy computations; the author takes full responsibility for the contents of this paper.

#show bibliography: set text(size: 9.2pt)
#bibliography("refs.bib", style: "ieee")
