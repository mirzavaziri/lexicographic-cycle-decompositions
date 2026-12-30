# Edge-by-edge checks of explicit cycle decompositions of graph products

Archived version: [doi:10.5281/zenodo.25810735](https://doi.org/10.5281/zenodo.25810735).

Hajos' conjecture says that every Eulerian graph on `n` vertices splits into at most `floor((n-1)/2)` edge-disjoint
cycles. In the lexicographic product `G[H]` every vertex of `G` is replaced by a copy of `H` and every edge of `G`
by a complete bipartite graph between two copies. For `G` with a Hamilton decomposition into `r` cycles and an
Eulerian `H` of order `m` with a decomposition into `s` cycles, the script builds explicit decompositions of `G[H]`
and checks them edge by edge: every piece must be a cycle, and the pieces must use every edge of `G[H]` exactly once.

## What the script checks

`lexicographic_cycle_decompositions.py` prints `PASS` or `FAIL` for each item.

| claim | range checked |
|---|---|
| Walecki: `K_{2k+1}` splits into the Hamilton cycles `W_i`, `{i, i+1}` lies on `W_i`, and these edges form a path | `k <= 15` |
| a translation layer `L_C(d)` of `C[K_m-bar]` has exactly `gcd(sum d, m)` cycles, each meeting every copy | every `d`, small `n` and `m` |
| the sequences `d^(y)` have sum 1 (`n` odd) or 2 (`n` even) and give a bijection at every step | odd `m <= 15`, `n <= 11` |
| absorbing the copies of each cycle of `H` into one cycle gives `mr + s + eps` cycles (`eps = 1` iff `n` even and `s` odd) | 252 products: `G` a cycle `C_3..C_9`, `K_5`, `K_7`, `K_9`, `K_{4,4}`, the octahedron; `H` empty, `K_3`, `C_5`, the bowtie, `K_5`, `K_7`, `K_9`, three triangles, random Eulerian graphs with a rainbow linear forest |
| the count equals half the maximum degree when `eps = 0` and some vertex of `H` has degree `2s`; Hajos' bound holds | the same products |
| `K_n[bowtie]` (`n` odd) has degrees `5(n-1)+2`, `5(n-1)+4` and splits into `5(n-1)/2 + 2` cycles | `n <= 9` |
| `cd(K_n[K_m]) = mr + (m-1)/2` | `n` odd, `m <= 9` |
| the six levels of the game: Eulerian, the stored decomposition is valid and as short as the degree bound allows | bowtie, `K_5`, `K_{4,4}`, octahedron, `K_7`, `C_4[K_3]` |
| for `C_4[K_3]` the construction gives 5 cycles, one more than the stored 4-cycle decomposition; `C_3[K_3] = K_9` gives 4 | |
| 2, 12 and 576 Latin squares of orders 2, 3, 4; row signs (all equal for order 3, product +1 for order 4, -1 for order 2) | exhaustive |
| no layered absorption along `C_4` for `m = 3`, `k = 1, 2`; none of `C_l[K_2-bar]` for odd `l`; existence for `m = 3` along `C_3` | exhaustive |
| the five cycles of the example decompose `C_4[K_3 + K_1]`, whose vertices of the triangle have degree 10 | |
| `Z_m` has a complete mapping exactly for odd `m`; `Z_2^2` has one | `m <= 10` |
| the group, complete mapping and element `g` exist for every `m >= 5`, `m != 2 (mod 4)`, and give a layered absorption of one cycle along a triangle; the table of three Latin squares for `m = 4` | `m <= 32` |
| lifting along `C_l` by inserting two steps: `C_l[K_m-bar]` plus the `l` copies of a cycle split into `m + 1` cycles | `l = 3, 5, 7`, `m <= 16` |
| `G` of odd order, `m != 2 (mod 4)`, `s <= r`: `G[H]` splits into `mr + s` cycles, one absorbed cycle per Hamilton cycle of `G` | seven products with `G = K_5, K_7, K_9` and `m = 4, 5, 8, 9, 12` |
| bounded searches for the three-Latin-squares conjecture (random first two squares, backtracking third) | `m = 4..7`, up to `k = 3` cut edges, matchings and paths |

The decomposition of `C_4[K_3]` into four Hamilton cycles is the one stored in the game (found there by search);
here it is only verified.

## Running

```bash
python3 lexicographic_cycle_decompositions.py          # all checks, about 15 seconds
python3 lexicographic_cycle_decompositions.py --quick  # smaller ranges, about 3 seconds
python3 -m unittest discover -s tests                  # unit tests (they run the quick checks)
```

Python 3.8 or later, standard library only. The exit status is 0 exactly when every check passes. The random
graphs and the conjecture searches use fixed seeds, so every run is the same. The output of a full run is in
`RESULTS.txt`.

## The game

The research game CycLess at https://cycless.arith.land asks players to draw an Eulerian graph as few cycles as
possible; its six levels, their targets and the hints it shows are the decompositions and bounds verified here,
and its Walecki viewer shows the decomposition of `K_{2k+1}` checked above.

## License

MIT. See `LICENSE`.
