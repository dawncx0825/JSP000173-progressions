#set document(title: "Three-term progressions and the threshold for longer progressions", author: "Xiru An")
#set page(paper: "a4", margin: (x: 26mm, top: 23mm, bottom: 22mm), numbering: "1", number-align: center)
#set text(font: "Libertinus Serif", size: 12pt, lang: "en")
#set par(justify: true, leading: 0.69em, spacing: 0.8em)
#set heading(numbering: "1.")
#show heading.where(level: 1): it => block(above: 1em, below: 0.75em, text(size: 14pt, it))
#let done = h(1fr) + $square.stroked$
#align(center)[
 #text(size: 17pt, weight: "bold")[Three-term progressions and the threshold#linebreak() for longer progressions]
 #v(0.5em)
 #text(size: 12pt)[Xiru An]
]
#v(0.4em)

Let $T(A)$ count the increasing three-term arithmetic progressions in a finite set $A$ of positive integers. Each is counted once, by its two endpoints. For $k >= 4$, write $F_3(N,k)$ for the least integer $r$ such that every $N$-element set with $T(A) >= r$ contains an increasing $k$-term arithmetic progression.

*Theorem 1* (Erdős problem 179). _As $N$ tends to infinity,_
$ F_3(N,4) = o(N^2), quad
  lim_(N -> infinity) (log F_3(N,k))/(log N) = 2 quad "for every fixed" k >= 4. $

The proof uses three translated layers for the lower bound. For the upper bound we extract a set with few differences, then apply partite hypergraph removal directly to four copies of this set. All logarithms are natural.

= The threshold and the lower bound

Call a set $k$-free if it contains no increasing $k$-term progression. A $4$-free set of size at most $N$ can be enlarged to a $4$-free set of size $N$. At each step adjoin a positive integer larger than twice every old member. A new progression would end at this integer, yet its third term would exceed half its last term. Starting with the empty set also proves existence. Since $T(A) <= N^2$, the threshold equals one plus the maximum of $T(A)$ over $k$-free $N$-sets.

Let $m >= 1$ with $3m <= N$. Choose a $3$-free set $B subset.eq {0, dots, m-1}$ of maximum size $r$. For $(x,y,z) in B^3$ the integer $t=x+z+m-y$ takes at most $3m$ values, all in $[0,3m)$. Fix a value attained at least $r^3/(3m)$ times. Form the union of the three layers
$ {1+2x : x in B}, quad {1+9m+t+y : y in B}, quad {1+20m+2z : z in B}. $
Each triple giving $t$ yields an increasing three-term progression, and its endpoints recover $x,z$, hence $y$. A point in layer $i in {0,1,2}$ is $1+10m i+e$ with $-m <= e <= 3m$. The second difference of three errors has absolute value at most $8m$. Consequently the layer indices of any progression themselves form a progression. Four indices must all coincide, which is impossible since each layer is an affine copy of $B$.

Padding the union and using the Behrend bound from Mathlib, we obtain
$ 3m F_3(N,k) >= r^3, quad r >= m exp(-4 sqrt(log m)). $
Taking $m = floor(N/3)$ for $N >= 6$ yields
$ 2 log N - 2 log 6 - log 3 - 12 sqrt(log N) <= log F_3(N,k) <= 2 log N + log 2. $
Here $N/6 <= m <= N$ and $F_3(N,k) <= N^2+1$. Division by $log N$ proves the second assertion.

#pagebreak()
= A large subset with few differences

For a finite set $U$ of integers let $r_U(d)$ count ordered pairs in $U^2$ of difference $d$. If $n <= L r_U(d)$ for every $d in D$, summing over $D$ gives
$ n abs(D) <= L abs(U)^2. $ <popular>

*Lemma 2.* _Suppose $n=abs(A)>0$ and $n^2 <= q T(A)$ for a positive integer $q$. Set $L=64q^2$. There is a subset $B subset.eq A$ such that_
$ n <= 4q abs(B), quad abs(B-B) <= 16 q^2 L^2 abs(B). $

_Proof._ Let $S={2a : a in A}$ and $D={d in A-A : n <= L r_S(d)}$. Then $abs(D) <= L n$ by summing representations. For $t in A$ put
$ W_t = {x in A : x+t in S}. $
Every progression counted by $T(A)$ has a smaller endpoint $x$ and larger endpoint $t$ with $x in W_t$. Thus $q sum_(t in A) abs(W_t) >= n^2$.

For $W subset.eq A$, let $b(W)$ count ordered pairs $(x,y) in W^2$ with $x-y in.not D$. Each such pair in $A^2$ belongs to $W_t^2$ for at most $r_S(x-y)$ choices of $t$, since $(x+t,y+t)$ is a representation in $S^2$ that determines $t$. Hence
$ 64 q^2 sum_(t in A) b(W_t) <= n^3. $
For at least one $W=W_t$ we must have
$ n^2 + 32 q^2 b(W) < 2 q n abs(W). $
Indeed the sum of the left sides is at most $3 n^3/2$, and that of the right sides is at least $2 n^3$. In particular $n <= 2q abs(W)$, so $32 q^2 b(W) < 4 q^2 abs(W)^2$.

For $x in W$ set $M_x={z in W : x-z in.not D}$. Keep the points $x$ with $4 abs(M_x) <= abs(W)$ and call the resulting set $B$. Since
$ abs(W without B) abs(W) <= 4 sum_(x in W) abs(M_x) = 4 b(W) < abs(W)^2/2, $
we have $abs(W) <= 2abs(B)$. For $x,y in B$ at least $abs(W)/2$ choices of $z$ avoid both $M_x$ and $M_y$. They give distinct pairs $(x-z,y-z) in D^2$ of difference $x-y$. It follows that $n <= 4q r_D(d)$ for all $d in B-B$. Summing again gives
$ n abs(B-B) <= 4 q abs(D)^2 <= 4q L^2 n^2 <= 16 q^2 L^2 n abs(B). $
Cancel $n$ to finish the proof. #done

#pagebreak()
= A family of simplices with no shared faces

Let $B$ be $4$-free, write $b=abs(B)>0$, and suppose $abs(B-B) <= K b$ for a positive integer $K$. Write $j B$ for the sum of $j$ copies of $B$. The subtraction form of the Plünnecke–Ruzsa inequality gives
$ abs(4 B) <= K^4 b, quad abs(6 B - B) <= K^7 b. $
For $x=(x_0,x_1,x_2,x_3) in B^4$, put
$ S(x)=x_0+x_1+x_2+x_3, quad T_1(x)=x_1+2x_2+3x_3. $
Map $(x,t) in B^4 times B$ to $(S(x),T_1(x)-t)$. The image lies in $4B times (6B-B)$, of size at most $K^11 b^2$. Fix parameters $(u,v)$ with at least $b^5/(K^11 b^2)$ preimages. Distinct preimages give distinct tuples $x$, since $x$ and $v$ determine $t$.

View the four coordinates as four disjoint copies of $B$. For each $i in {0,1,2,3}$ let $E_i$ be the set of tuples $x in B^4$ satisfying
$ T_1(x) - v + i (u-S(x)) in B. $
The coefficient of $x_i$ vanishes. Thus $E_i$ depends only on the three coordinates other than $i$. We call these coordinates the face of type $i$. A simplex is a tuple whose four faces all satisfy the corresponding conditions. Let $C$ be the set of simplices, the intersection of the four $E_i$. Each preimage above gives an element of $C$, so
$ b^5 <= K^11 b^2 abs(C). $

For $x in C$ the four forms constitute a progression in $B$ with common difference $u-S(x)$. A negative difference becomes positive on reversing the progression. Since $B$ is $4$-free, $S(x)=u$ for every $x in C$, and any three coordinates recover the fourth. Thus two distinct members of $C$ cannot share a face of the same type.

There is a useful counting consequence. Fix $i$ and any subset $U subset.eq C$. Replace coordinate $i$ of each member of $U$ by every value of $B$. This yields exactly $b abs(U)$ distinct tuples, because we can recover the original tuple from its face and read the replacement value from the remaining coordinate. Taking $U=C$ gives
$ b abs(C) <= b^4. $
The same observation will control how many members of $C$ can be destroyed when we remove faces.

#pagebreak()
= Removal and the subquadratic bound

We use the following four-part case of Tao's partite hypergraph removal lemma, in the quantitative form formalized by Gabriel Dahia. Given $eta > 0$, put
$ R(eta) = op("ack")(18, 4 + ceil(1/eta)), $
where $op("ack")$ is the Ackermann function as defined in Mathlib. If the four sets $E_i$ depend only on their respective faces and $abs(C) <= b^4 / R(eta)$, there are sets $E'_i subset.eq E_i$, still depending only on those faces, with empty intersection and
$ abs(E_i without E'_i) <= eta b^4 quad (0 <= i <= 3). $
Here the deletion bound counts complete tuples.

Take $eta=1/(8K^11)$. If $b >= R(eta)$, the estimate $b abs(C) <= b^4$ permits removal. For $U_i = C without E'_i$, replacing coordinate $i$ of any tuple in $U_i$ leaves it in $E_i without E'_i$. The counting observation on the preceding page gives
$ b abs(U_i) <= eta b^4, quad b abs(C) <= 4 eta b^4, $
since the four $U_i$ cover $C$. Combining this with the lower bound yields
$ b^6 <= K^11 b^2 dot b abs(C) <= 4 K^11 eta b^6 = b^6/2. $
This contradiction proves $b < R(1/(8K^11))$.

Now fix a positive integer $q$ and put $K=16q^2 (64q^2)^2$. If a $4$-free $N$-set has $N^2 <= q T(A)$, Lemma 2 provides just such a $B$, with $N <= 4q b$. This bounds $N$ in terms of $q$ alone. Thus for all sufficiently large $N$, applying the strict reverse inequality to a maximizing set gives
$ q F_3(N,4) < N^2 + q <= 2 N^2. $
As $q$ is arbitrary this proves the first assertion of Theorem 1. #done

#v(0.3em)
*Formal proof and sources.* The Lean declarations #raw("JSP173.threshold_iff") and #raw("JSP173.erdos179") give the threshold interpretation and Theorem 1. The lower bound uses Mathlib's #raw("Behrend.roth_lower_bound"). The two sumset estimates use Mathlib's Plünnecke–Ruzsa inequalities. For the removal statement see T. Tao, #link("https://doi.org/10.1016/j.jcta.2005.11.006")[_A variant of the hypergraph removal lemma_], Theorem 1.13, and G. Dahia, #link("https://github.com/gdahia/HypergraphRemovalLemma/blob/5c86d4a2784fb7905f72b1116f134a85814fd945/HypergraphRemovalLemma/Partite.lean#L272-L280")[Lean formalization of partite removal].
