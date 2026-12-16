# Lifting cube partitions through parallel layers

## Original statement

For positive integers $k,r$, take $D\subseteq\{1,\ldots,k\}$ and a nonempty family $A$ of partitions in dimension $k$ allowing $D\cup\{0\}$. Let $a(S)$ count members with singleton set exactly $S$ and $K$ count the positive values with their indices. Then $f_{D\cup\{r\}}(k+r)\ge\sum_S a(S)^{2^r}\ge |A|^{2^r}/K^{2^r-1}$.

## Source or original work

Guo, Kuang and Wang give the proof in the cited edition.

## Definitions and assumptions

A subcube of the binary cube fixes some coordinates. Its dimension counts the free coordinates. Put $n=2^{d-1}$. Write $f_D(d)$ for the number of partitions with dimensions in $D$, a single index for one allowed dimension and no index for unrestricted dimensions.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

On some problems of subcube partitions

https://arxiv.org/pdf/2612.06977v1

File SHA-256: 7910b2d62731cc1805027b4c153c29045c5f75af0f08e5a6210fd5f400b5b1cb

p. 7, Lemma 2.3

Lemma 2.3 . Let k,r be positive integers and \mathcal{D}\subseteq[k] . Let \mathcal{A}\subseteq\mathcal{P}_{\{0\}\cup\mathcal{D}}(k) be a nonempty family of subcube partitions of Q_{k} . For each S\subseteq V(Q_{k}) , let a(S) be the number of partitions in \mathcal{A} whose singleton parts are exactly \{\{v\}:v\in S\} , and let K=|\{S:a(S)>0\}| . Then f_{\mathcal{D}\cup\{r\}}(k+r)\geq\sum_{S}a(S)^{2^{r}}\geq\frac{|\mathcal{A}|^{2^{r}}}{K^{2^{r}-1}}. (2.2)
