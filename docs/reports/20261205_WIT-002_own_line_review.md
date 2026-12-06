# WIT-002 — Witness own-line audit

| id | title | status | date | version |
|---|---|---|---|---|
| `WIT-002` | Witness own-line audit: criterion quantities, source form, rendered form | open — 4 mechanical rows and 7 judgement rows, nothing applied | 2026-12-05 | 1.3.0 |

Read-only audit of every `\witness` mark against the criterion this repository
states in `docs/citations.md` §6.10 / §6.12 and against the family heuristic,
cross-checked against the rendered artifact and against `WIT-001`. Nothing was
edited; the disposition list at the end is what needs a ruling.

Read-only audit. Repository at HEAD `1804588` (working tree clean); rendered artifact
`build/document-v1.3.0.pdf` (99 pages). Criterion read from `docs/citations.md` §8
(index, lines 152–153: "writing rules (§6.5), the quantified inline / own-line
criterion (§6.10), the own-line rendering form (§6.12), the alphabet (§6.9)") which
defers to `docs/witness-contract.md`. Reference comparison: the repository's own
`docs/reports/20261116_WIT-001_criterion_sites.md`, generated at snapshot `19e96cb`
(source has since moved +496/−366 lines across the seven chapter files).
Census artifacts: `cw03_census_final.md` (223-row table, §7 below),
`cw03_index_verdicts.json`, `cw03_audit.json`.

---

## 1. Rule quoted vs family standard

**Repo criterion (authoritative), `witness-contract.md` §6.10, line 758–766:**

> "A claim whose id list carries **two ids or more and 35 characters or more** goes on
> a line of its own `\witness[ids]{X}` **only if the mark closes its sentence, does not
> close a list item, and stands at least 75 words from the nearest block of its
> paragraph**; every other site stays inline … Two labelled **heuristics** amend the
> cost and position conditions (gates 2 and 4): `u` takes the verdict from the list the
> mark sits in, `p` prefers a line of its own at a paragraph close … Gates 1 and 3
> (`k ≥ 2`, `r = 0`) are absolute: no heuristic lifts them."

Quantities (§6.10 lines 770–776): `k` = count of `,`+1 in the optional argument;
`L` = that argument with `\_` unescaped to `_`; `r` = words of the same sentence after
the mark, up to the next `.`/`!`/`?`, math and macros not counted; `d` = words to the
**nearest** `\witness` block of the same (blank-line-separated) paragraph, `—` when the
paragraph has no block; `i` = 1 iff the mark closes an `\item`. Four gates (lines
778–804): `k ≥ 2`, `L ≥ 35`, `r = 0`, `i = 0 and d ≥ 75`. Order of decision (lines
864–867): gate 1, gate 3, `u`, `p`, gates 2 and 4.

§6.12 rendering: S4 right edge on the margin (measured 540.00 pt, gap 0.01 pt);
S5 "The mark never carries terminal punctuation: no `.`, no `,` after the closing `}`
… the sentence closes before the block (gate `r = 0`)"; S7 the source position picks
the branch (`\ifvmode` → block, `\ifhmode` → inline, "no `\par`, no indent, no space
is eaten"); S8 break priority `, ` first, `_` only as fallback, acceptance "compile …
assert **0 Overfull/Underfull `\hbox`** in the blocks".

**Family standard (this audit's heuristic lens).** A mark goes on its own line only if
ALL of: (a) it closes its sentence (residual 0); (b) it does not close an `\item`;
(c) it stands ≥ 75 words from the **previous** block of the paragraph (document order,
measured to the previous block, not to the start of the mark's own line); AND `k ≥ 2`
and `L ≥ 35`. Own-line form: sentence period BEFORE the mark, mark starts the next
line, nothing follows it. One disposition for a whole list; uniformity governs closing
marks of a container only.

**Differences that matter.**

| axis | family standard | repo §6.10 |
|---|---|---|
| distance | previous block, document order | nearest block of the same paragraph (either side) |
| paragraph-close | no `p` heuristic | `p` lifts any candidate to own-line |
| list uniformity | one disposition per list | `u` heuristic, abstains without a census |
| undecidable | gloss/legend uses not governed | legend/meta uses counted separately (6 at this repo) |
| punctuation | period must precede the block (form) | S5: no punctuation after `}`; sentence closes before block via `r = 0` |

Both standards share gates 1–3 and `i = 0`. The two verdicts therefore differ only
where `p` or the `d`-definition decides: **35 sites** (34 decided by `p = 1`, 1 by the
`d` definition — `03-derivations.tex:384`, previous block 0 words away in document
order but in a different blank-line paragraph, so `d_para = —`).

---

## 2. Census (223 marks)

Full 223-row table in §7 (`cw03_census_final.md`), columns: site, k, L, r, i,
d_prev (family), d_para (repo), p, source form, render, both verdicts, both
mismatch flags.

**Totals.** 223 marks = 203 `P` + 20 `N`. Source forms (line regex): 132
ALONE-CLOSER, 81 MIDLINE, 6 LINE-END, 4 ALONE-PROSE. Render (PyMuPDF geometry over
the PDF, cross-checked against the macro's `\ifvmode` branch): **123 block / 100
inline**, per file 01: 1/3, 02: 46/31, 03: 14/11, 04: 55/46, 05: 0/1, 06: 0/2,
appendix: 7/6 — byte-identical to the "after" column of WIT-001.

**Reconciliation with the supplied census (222 / 119 / 128 / 88 / 0).**

| supplied | measured | explanation |
|---:|---:|---|
| 222 marks (202 P) | **223 (203 P)** | line regex misses the multi-line mark `02-methods.tex:520` (k=10, L=235, spans 3 source lines) |
| 119 with k≥2 & L≥35 | **116** (contract L) | supplied used raw L with `\_` kept (raw k≥2 = 120 incl. multiline → 119 excl.) and still missed the multiline mark; WIT-001's own table = 115 (unescaped L, but `appendix` L was 28 at 19e96cb, now 35) |
| 128 alone on their line | 136 ALONE total = 128 exact single-line + 7 comment-trailing + 1 multi-line | strict line-regex subset |
| 88 followed by prose | 81 MIDLINE + 6 LINE-END + 1 multiline-start = 88 | ✓ |
| 0 with a period before them | 0 same-line period-before; 7 block renders lack a period before the block (§3.4) | different metric, both true |

**Gate quantities.** k≥2: 131. k≥2 ∧ L≥35: 116. `r > 0`: 25 by forward scan
(exactly WIT-001's 25), 23 under the semantic reading (sentence closed before the mark
⇒ r = 0; flips at `02-methods:376` and `03-derivations:200`). At k≥2 the two readings
agree: **4 residual sites — 04:30 (r=24), 04:31 (12), 04:224 (14), 04:287 (10)**,
identical to WIT-001's four (04:30, 04:31, 04:217, 04:278 at their line numbers), so
gate 3 outcomes match at all 131 candidates. `i = 1`: 0 marks (no mark closes an
item; their `u` column is `—` on every row — agreement). `p = 1`: 176 (their table
175; 8 row-level p disagreements, net +1, from paragraph-boundary drift).

**Verdicts.**

| standard | MUST own-line | MUST inline | undecidable |
|---|---:|---:|---:|
| family (this task) | 90 | 127 | 6 |
| repo §6.10 (authoritative) | 125 | 92 | 6 |
| WIT-001 applied | 123 | 100 | — |

The repo row reconciles with WIT-001 exactly: 92 inline + 6 gloss (they gate-1 inline)
+ 2 sites that flipped to own-line by source drift (§3.3) = their 100; 123 + 2 = 125.

---

## 3. Mismatches

### 3.1 Family standard vs source form — 50

- **48 forward** (source form = own-line, verdict = inline): 35 render as **block**
  (visible defect under the family lens) and 13 render as **inline** (source line is
  mark-only but the paragraph above is open, so `\ifhmode` → inline branch; render
  already agrees with the verdict, only the line form disagrees).
  Gate-failure breakdown of the 48: d<75 only 22, L<35 only 10, k<2+L<35 8,
  L<35+d<75 4, k<2+L<35+d<75 2, k<2+L<35+r>0+d<75 1, k<2+L<35+r>0 1.
- **2 reverse** (source form = inline, verdict = own-line, both standards agree):
  `03-derivations.tex:371` (k=4, L=45, r=0, d_prev=408, d_para=—) and
  `03-derivations.tex:409` (k=3, L=67, r=0, d_prev=182, d_para=191). Both render
  inline → **render mismatch under both standards**.

**Family vs render: 37** = 35 block-renders that the family would inline + the 2 reverse.

### 3.2 Repo §6.10 vs source form — 15 (render: 2)

- **13 forward**, all render **inline** already (mark alone on its line, paragraph open
  above → inline branch), so the PDF agrees with the verdict; only the source line form
  says "own-line": `02-methods:89, 97, 111, 320, 346, 376, 745, 1220`;
  `03-derivations:200, 205, 512`; `04-implications:458, 1434`.
  Gate-failure breakdown: k<2+L<35 8, k<2+L<35+d<75 2, k<2+L<35+r>0+d<75 1,
  k<2+L<35+r>0 1, L<35 only 1 (`03-derivations:200`, k=2, L=32).
- **2 reverse** — the same `03:371` / `03:409` above. **Repo render mismatches: 2.**

### 3.3 The two reverse sites are source drift, not a rule disagreement

WIT-001 moved both block → inline, reason "gates 2/4 not met", recording `d = 43`
(`03:362` in their numbering) and `d = 36` (`03:398`) — nearest same-paragraph block
closer than 75 words at snapshot `19e96cb`. On the current source the enclosing
paragraphs contain no other block (`d_para = —`) or one 191 words away (`d_para = 191`),
because blank lines were inserted around marks in the intervening edits
(+496/−366 lines). With `d` no longer failing, gates 2+4 pass and both standards say
**own-line**, while the applied shape is inline → 2 render mismatches. Their applied
state matched their snapshot; the source moved under it.

### 3.4 Form defects (family period-before rule; S5 neighbourhood)

7 block renders whose sentence does not close before the block
(`closed_before = False`): `02-methods:650`, `03-derivations:384`,
`03-derivations:443`, `04-implications:1240`, `04-implications:1329`,
`04-implications:1387`, `appendix:269`. In each, the text before the block ends in a
colon/paren/`%`-comment rather than a period; in `03:443` the sentence's period sits
inside the display that follows the block. Four of the seven
(650, 384, 1329, 269) are in the 35-site divergence set anyway; three
(443, 1240, 1387) keep the block under both standards.
Conversely, **0 of 123 blocks carry terminal punctuation after `}`** (S5 clean: all 58
marks with `.`/`,`/`;` after `}` are MIDLINE/inline). 7 block lines carry a trailing
source comment (`02:734, 02:858, 03:602, 04:92, 04:426, 04:1147, 04:1387`) — invisible
in the PDF, source-hygiene only.

### 3.5 Family-vs-repo divergence — 35 sites

All 35 are `fv = MUST inline`, `rv = MUST own-line`: 34 with `p = 1` (the repo's
paragraph-close heuristic lifts them; the family has no `p`), 1 with `p = 0`
(`03-derivations:384`, the `d`-definition difference, stacked 0 words after `03:382`).
These are exactly the 35 block-renders the family would inline — the entire
family-render-mismatch set minus the 2 reverse sites. Sites (family lens would inline):
02: 40, 140, 223, 559, 566, 614, 650, 674, 687, 709, 787, 1006, 1024, 1171, 1269, 1328;
03: 235, 382, 384; 04: 112, 123, 131, 349, 357, 426, 555, 1083, 1202, 1212, 1301,
1329, 1357, 1661, 1776; appendix: 269.

### 3.6 Against WIT-001 row by row

207 of 223 rows pair exactly on (file, k, L) despite the drift. Of those:
**199 verdicts agree, 8 differ** — the 6 gloss/legend uses (they verdict "gate 1" →
inline; this audit marks them UNDECIDABLE per the legend/meta exemption; render is
inline either way, zero action) and the 2 drift reverse sites of §3.3. Applied shape
vs measured render: **0 disagreements** on all paired rows and on every per-file total.
Cell-level: 5 `d` disagreements and 8 `p` disagreements, all attributable to the
+496/−366 paragraph restructure between `19e96cb` and HEAD.

---

## 4. PDF findings (`build/document-v1.3.0.pdf`, 99 pages)

**Geometry.** Text right edge (97th percentile of 7,008 line right-edges) =
**540.01 pt**. 114 mark-only rendered lines: **100 flush-right** (single-line blocks;
x1 = 540.0 ± 0.1, gap ≤ 0.1 pt — S4 satisfied) and **14 left-aligned at x0 = 72.0**
(inline-branch marks alone on their line; 4 of them carry the sentence period:
`P[lattice_radius_conjugate].`, `N[entropy_max_at_half].`,
`P[bulk_boundary_isometry].`, `N[gap_survives_transmutation].`). **0 blocks render
ragged-left**; the ragged-left-looking lines are inline marks at line start, exactly
the distinction hypothesis (3) asked for — right-aligned is the correct block form
(S4's own measured 540.00 pt matches this build).

**Wraps.** 123 block renders = 100 single-line + **23 wrapped**; every wrapped block
breaks **at a comma** (23/23; S8 priority respected — 0 block wraps at `_`), first
line flush-right unclosed, continuation flush-right (x1 540.0–540.1).

**Inline line-boundary splits: 10** — inline-branch marks crossed by a line break:
9 break at the `_` fallback, 1 at a comma. All 10 are prose wraps through a mark
(pages 17, 32, 40, 49, 50×2, 51, 53, 56, 89); four of them sit in k≥2 lists where a
comma break existed earlier on the same line (`03:371`, `04:31`, `04:224`, and the
`ds_ricci_from_` site) — eyeball rows for S8's stated priority, no overfull results
from them.

**Orphaned full stops: 8 lines consisting of `.` alone** (pages 4, 16, 23, 33, 37,
53, 56, 60) — in every case the previous line is display-equation content and the next
line is the equation number (`(1.2)` … `(4.29)`): these are equation-final periods
wrapped inside their own display, **not** witness blocks. Source cross-check: 0
period-only lines follow an ALONE mark anywhere in `src/chapters/`. The family worry
("a period after the block prints as an orphaned full stop") does not occur in this
build; and by S5/S4 no block carries a trailing period at all.

**Box warnings.** `build/main.log`: 6 Overfull `\hbox`, 12 Underfull `\hbox`,
7 Underfull `\vbox`; **0 of the 25 warnings' paragraph text contains any mark id**
(checked against all 223 marks' ids) → S8's acceptance ("0 Overfull/Underfull in the
blocks") holds; the warnings are ordinary prose/equation paragraphs.

---

## 5. Uniformity findings

- **`u` (newline-separated lists): vacuous at this repository.** 0 marks sit inside
  `enumerate`/`itemize`/`description` (`i = 1` at 0 marks; their `u` column is `—` on
  all 223 rows), and there are no imported-statement runs. `u` abstains everywhere;
  no list-uniformity defect is possible, under either standard.
- **Containers with ≥2 marks: 15** (theorem/remark/proposition/corollary
  environments), all with mixed inline + own-line dispositions. None is a list, so
  neither `u` nor the family's one-disposition-per-list rule applies to them; the
  family's closing-mark uniformity rule is the only lens.
- **Closing-mark uniformity (family lens): 2 containers violate it** —
  `04-implications` remark (closing marks 1770 own-line / 1776 inline / 1813 own-line)
  and `appendix` remark (267 own-line / 269 inline). Under the repo rule: **0**
  violations (all closing marks own-line via `p`).
- **Stacked block pairs: 2** — `03-derivations:382/384` and `appendix:267/269`
  (two blocks in immediate succession, 0 words between). The repo keeps both pairs
  (384 and 269 pass gates 2+4 with `d_para = —`; 382 and 267 via `p`); the family
  dissolves the second block of each pair (d_prev = 0 < 75, and 382 also fails
  L ≥ 35). Monotone-prose question — see §6.
- **Same-sentence pairs: 8**, dispositions uniform within each pair (both inline or
  both undecidable gloss); no mixed-sentence defect.

---

## 6. Disposition — APPLY NOTHING

### MECHANICAL rows (regex-safe: the rule fixes the edit, no author input needed)

| id | action | sites | effect |
|---|---|---|---|
| M1 | Join the mark's line into its sentence line (source-form hygiene: line-regex calls it own-line, verdict is inline, render is already inline) | 13: `02-methods:89, 97, 111, 320, 346, 376, 745, 1220`; `03-derivations:200, 205, 512`; `04-implications:458, 1434` | source only, 0 render change |
| M2 | Move trailing source comment off the mark line (S5 "nothing follows it"; comment does not print) | 7: `02-methods:734, 858`; `03-derivations:602`; `04-implications:92, 426, 1147, 1387` | source only, 0 render change |
| M3 | Split sentence at the mark: period before the mark, mark on its own line | 2: `03-derivations:371`, `03-derivations:409` | render inline → block; **both standards agree MUST own-line on current source**; reverses WIT-001's applied move, which was correct only at `d = 43/36` measured at `19e96cb` — re-measure intent before applying (see J3) |
| M4 | Insert the missing sentence period before the block where the sentence is otherwise complete | 3 stay-block sites: `03-derivations:443` (period currently inside the following display — relocate, do not duplicate), `04-implications:1240`, `04-implications:1387` (also covered by M2) | source only, 0 render change |

### JUDGEMENT rows (author's call)

| id | question | sites / numbers |
|---|---|---|
| J1 | Which standard governs the 35 divergences: repo `p` keeps the block (their own criterion, applied state), family heuristic would inline all 35? | 35 sites (§3.5); 34 rest on `p = 1`, 1 (`03:384`) on the `d` definition |
| J2 | 2 reverse sites: confirm the post-`19e96cb` paragraph structure is intended, then M3 applies; if the old paragraph geometry was intended, WIT-001's inline stands | `03-derivations:371` (d_para —), `03-derivations:409` (d_para 191) |
| J3 | Gloss/legend classification: 6 literal `{...}` uses — UNDECIDABLE (this audit) vs gate-1 inline (WIT-001); render inline either way, no action beyond the label | `01-introduction:302` ×2, `04-implications:559`, `06-conclusions:32` ×2, `appendix:6` |
| J4 | 4 remaining FORM sites where the period relocation interacts with a display, a stacked block, or a divergence already under J1 | `03-derivations:384` (stacked), `02-methods:650`, `04-implications:1329`, `appendix:269` (all also in J1) |
| J5 | Stacked pairs: keep both blocks (repo) or dissolve the second (family monotone-prose reading of d_prev = 0) | `03-derivations:382/384`, `appendix:267/269` |
| J6 | 10 inline line-boundary splits (9 at `_`, 1 at comma); 4 have a comma break available earlier on the line — accept as legal S8 fallback (0 box warnings touch marks) or re-tune | pages 17, 32, 40, 49, 50×2, 51, 53, 56, 89 |
| J7 | r-convention: forward-scan r (25 sites, matches WIT-001's count) vs semantic r (23; sentence closed before mark ⇒ 0). No k≥2 verdict changes either way; pick one for the census record | flips only at `02-methods:376`, `03-derivations:200` |

### Operator hypotheses — verdicts

1. **Uneven placement (many close sentences, other conditions ignored): CONFIRMED.**
   200/223 marks close their sentence and 176 sit at a paragraph close, yet only 125
   earn own-line under the repo rule (90 under family). 48 alone-on-line marks fail ≥1
   family gate (22 fail only d ≥ 75, 10 only L ≥ 35, 8 k<2+L<35, …); 13 fail an
   absolute repo gate. Conversely 2 inline-form marks pass every gate (the §3.3 pair).
2. **Many N marks at line end, not in a sentence → good candidates: REFUTED.**
   Of 20 N marks: 17 MIDLINE, 2 ALONE-PROSE, 1 ALONE-CLOSER; 19/20 render inline
   (N k≥2 = 1 site only). N marks are inline because they carry one id (gate 1), not
   because of class — the data confirms §6.10's "shape decided by ids, never class".
3. **Some marks render ragged left; right-aligned blocks are correct: CONFIRMED with
   the requested distinction.** All 100 single-line blocks are flush-right to
   540.0 ± 0.1 pt (text edge 540.01); all 23 wrapped blocks flush on both lines; the
   14 left-aligned mark-only lines are inline-branch (x0 = 72.0), not broken
   `\raggedleft` boxes. 0 blocks ragged-left.
4. **Functional rather than semantic migration: CONFIRMED.** WIT-001's 72 applied
   moves (69 block→inline, 3 inline→block) are each keyed to a gate number
   (k, L, d, r, p) in its reason column; shape tracks k exactly (k≥2: 123 block /
   8 inline; k<2: 92 inline) and is independent of class once k is fixed.

---

## 7. Full census table (223 rows)

Columns: `# | Site | k | L | r | i | d_prev | d_para | p | source form | render |
family verdict | repo 6.10 | family mismatch | repo mismatch`.
Counts: family mismatch 50 (48 forward, 2 reverse); repo mismatch 15 (13 forward,
2 reverse). `r` = contract-literal residual (sentence closed before the mark ⇒ 0);
`d_prev` = family previous-block distance (document order, `—` = no previous block);
`d_para` = repo nearest same-paragraph block (`—` = paragraph has no block).

| # | Site | k | L | r | i | d_prev | d_para | p | source form | render | family verdict | repo 6.10 | family mismatch | repo mismatch |
|--:|------|--:|--:|--:|--:|--:|--:|--:|---|---|---|---|---|---|
| 1 | 01-introduction.tex:302 | 1 | 3 | 0 | 0 | — | — | 0 | MIDLINE | inline | UNDECIDABLE | UNDECIDABLE | — | — |
| 2 | 01-introduction.tex:302 | 1 | 3 | 3 | 0 | — | — | 0 | MIDLINE | inline | UNDECIDABLE | UNDECIDABLE | — | — |
| 3 | 01-introduction.tex:345 | 1 | 6 | 0 | 0 | — | — | 1 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 4 | 01-introduction.tex:377 | 3 | 53 | 0 | 0 | — | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 5 | 02-methods.tex:32 | 4 | 50 | 0 | 0 | 1582 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 6 | 02-methods.tex:40 | 2 | 52 | 0 | 0 | 42 | — | 1 | ALONE-CLOSER | block | MUST inline | MUST own-line | own-line-src→inline | — |
| 7 | 02-methods.tex:45 | 1 | 15 | 0 | 0 | 25 | — | 1 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 8 | 02-methods.tex:59 | 4 | 72 | 0 | 0 | 128 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 9 | 02-methods.tex:70 | 1 | 23 | 0 | 0 | 44 | — | 1 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 10 | 02-methods.tex:89 | 1 | 17 | 0 | 0 | 141 | — | 1 | ALONE-CLOSER | inline | MUST inline | MUST inline | own-line-src→inline | own-line-src→inline |
| 11 | 02-methods.tex:97 | 1 | 14 | 0 | 0 | 162 | — | 1 | ALONE-CLOSER | inline | MUST inline | MUST inline | own-line-src→inline | own-line-src→inline |
| 12 | 02-methods.tex:103 | 3 | 56 | 0 | 0 | 178 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 13 | 02-methods.tex:111 | 1 | 14 | 0 | 0 | 6 | 15 | 1 | ALONE-CLOSER | inline | MUST inline | MUST inline | own-line-src→inline | own-line-src→inline |
| 14 | 02-methods.tex:126 | 4 | 88 | 0 | 0 | 106 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 15 | 02-methods.tex:140 | 2 | 32 | 0 | 0 | 51 | — | 1 | ALONE-CLOSER | block | MUST inline | MUST own-line | own-line-src→inline | — |
| 16 | 02-methods.tex:145 | 1 | 13 | 0 | 0 | 28 | — | 1 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 17 | 02-methods.tex:156 | 1 | 16 | 0 | 0 | 103 | — | 1 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 18 | 02-methods.tex:167 | 1 | 26 | 0 | 0 | 151 | — | 1 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 19 | 02-methods.tex:174 | 1 | 15 | 0 | 0 | 201 | — | 1 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 20 | 02-methods.tex:176 | 2 | 43 | 0 | 0 | 205 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 21 | 02-methods.tex:181 | 1 | 19 | 0 | 0 | 15 | — | 1 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 22 | 02-methods.tex:207 | 2 | 52 | 0 | 0 | 144 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 23 | 02-methods.tex:223 | 2 | 43 | 0 | 0 | 61 | — | 1 | ALONE-CLOSER | block | MUST inline | MUST own-line | own-line-src→inline | — |
| 24 | 02-methods.tex:246 | 3 | 47 | 0 | 0 | 123 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 25 | 02-methods.tex:280 | 4 | 68 | 0 | 0 | 205 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 26 | 02-methods.tex:292 | 1 | 22 | 0 | 0 | 59 | — | 1 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 27 | 02-methods.tex:309 | 2 | 43 | 0 | 0 | 197 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 28 | 02-methods.tex:320 | 1 | 14 | 0 | 0 | 49 | — | 1 | ALONE-CLOSER | inline | MUST inline | MUST inline | own-line-src→inline | own-line-src→inline |
| 29 | 02-methods.tex:330 | 1 | 13 | 0 | 0 | 132 | — | 1 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 30 | 02-methods.tex:346 | 1 | 24 | 0 | 0 | 185 | — | 1 | ALONE-CLOSER | inline | MUST inline | MUST inline | own-line-src→inline | own-line-src→inline |
| 31 | 02-methods.tex:376 | 1 | 17 | 0 | 0 | 308 | — | 0 | ALONE-PROSE | inline | MUST inline | MUST inline | own-line-src→inline | own-line-src→inline |
| 32 | 02-methods.tex:425 | 3 | 70 | 0 | 0 | 681 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 33 | 02-methods.tex:429 | 1 | 25 | 16 | 0 | 22 | 33 | 0 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 34 | 02-methods.tex:457 | 3 | 70 | 0 | 0 | 195 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 35 | 02-methods.tex:520 | 10 | 235 | 0 | 0 | 524 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 36 | 02-methods.tex:550 | 2 | 40 | 0 | 0 | 152 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 37 | 02-methods.tex:559 | 2 | 28 | 0 | 0 | 18 | — | 1 | ALONE-CLOSER | block | MUST inline | MUST own-line | own-line-src→inline | — |
| 38 | 02-methods.tex:566 | 2 | 29 | 0 | 0 | 13 | — | 1 | ALONE-CLOSER | block | MUST inline | MUST own-line | own-line-src→inline | — |
| 39 | 02-methods.tex:589 | 1 | 17 | 0 | 0 | 111 | — | 1 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 40 | 02-methods.tex:599 | 4 | 49 | 0 | 0 | 149 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 41 | 02-methods.tex:614 | 2 | 40 | 0 | 0 | 44 | — | 1 | ALONE-CLOSER | block | MUST inline | MUST own-line | own-line-src→inline | — |
| 42 | 02-methods.tex:633 | 2 | 44 | 0 | 0 | 107 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 43 | 02-methods.tex:650 | 2 | 28 | 0 | 0 | 105 | — | 1 | ALONE-CLOSER | block | MUST inline | MUST own-line | own-line-src→inline | — |
| 44 | 02-methods.tex:674 | 2 | 26 | 0 | 0 | 157 | — | 1 | ALONE-CLOSER | block | MUST inline | MUST own-line | own-line-src→inline | — |
| 45 | 02-methods.tex:687 | 3 | 41 | 0 | 0 | 22 | — | 1 | ALONE-CLOSER | block | MUST inline | MUST own-line | own-line-src→inline | — |
| 46 | 02-methods.tex:709 | 2 | 23 | 0 | 0 | 141 | — | 1 | ALONE-CLOSER | block | MUST inline | MUST own-line | own-line-src→inline | — |
| 47 | 02-methods.tex:734 | 3 | 73 | 0 | 0 | 143 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 48 | 02-methods.tex:737 | 1 | 11 | 0 | 0 | 6 | — | 1 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 49 | 02-methods.tex:745 | 1 | 19 | 6 | 0 | 29 | — | 0 | ALONE-PROSE | inline | MUST inline | MUST inline | own-line-src→inline | own-line-src→inline |
| 50 | 02-methods.tex:747 | 1 | 14 | 0 | 0 | 46 | — | 1 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 51 | 02-methods.tex:773 | 2 | 53 | 0 | 0 | 200 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 52 | 02-methods.tex:787 | 3 | 48 | 0 | 0 | 48 | — | 1 | ALONE-CLOSER | block | MUST inline | MUST own-line | own-line-src→inline | — |
| 53 | 02-methods.tex:821 | 7 | 156 | 0 | 0 | 175 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 54 | 02-methods.tex:858 | 3 | 62 | 0 | 0 | 235 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 55 | 02-methods.tex:900 | 3 | 75 | 0 | 0 | 286 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 56 | 02-methods.tex:918 | 1 | 9 | 0 | 0 | 146 | — | 1 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 57 | 02-methods.tex:937 | 3 | 71 | 0 | 0 | 223 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 58 | 02-methods.tex:989 | 2 | 42 | 0 | 0 | 343 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 59 | 02-methods.tex:1006 | 2 | 56 | 0 | 0 | 70 | — | 1 | ALONE-CLOSER | block | MUST inline | MUST own-line | own-line-src→inline | — |
| 60 | 02-methods.tex:1024 | 3 | 68 | 0 | 0 | 69 | — | 1 | ALONE-CLOSER | block | MUST inline | MUST own-line | own-line-src→inline | — |
| 61 | 02-methods.tex:1044 | 3 | 64 | 0 | 0 | 102 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 62 | 02-methods.tex:1062 | 1 | 14 | 0 | 0 | 126 | — | 1 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 63 | 02-methods.tex:1126 | 2 | 41 | 0 | 0 | 497 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 64 | 02-methods.tex:1155 | 3 | 44 | 0 | 0 | 233 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 65 | 02-methods.tex:1162 | 1 | 22 | 0 | 0 | 36 | — | 1 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 66 | 02-methods.tex:1171 | 7 | 154 | 0 | 0 | 74 | — | 1 | ALONE-CLOSER | block | MUST inline | MUST own-line | own-line-src→inline | — |
| 67 | 02-methods.tex:1220 | 1 | 20 | 0 | 0 | 431 | — | 1 | ALONE-CLOSER | inline | MUST inline | MUST inline | own-line-src→inline | own-line-src→inline |
| 68 | 02-methods.tex:1239 | 5 | 137 | 0 | 0 | 615 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 69 | 02-methods.tex:1256 | 7 | 147 | 0 | 0 | 135 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 70 | 02-methods.tex:1269 | 2 | 43 | 0 | 0 | 65 | — | 1 | ALONE-CLOSER | block | MUST inline | MUST own-line | own-line-src→inline | — |
| 71 | 02-methods.tex:1284 | 6 | 100 | 0 | 0 | 91 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 72 | 02-methods.tex:1292 | 1 | 18 | 0 | 0 | 22 | — | 1 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 73 | 02-methods.tex:1313 | 3 | 53 | 0 | 0 | 143 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 74 | 02-methods.tex:1328 | 3 | 50 | 0 | 0 | 73 | — | 1 | ALONE-CLOSER | block | MUST inline | MUST own-line | own-line-src→inline | — |
| 75 | 02-methods.tex:1337 | 1 | 22 | 0 | 0 | 68 | — | 1 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 76 | 02-methods.tex:1347 | 1 | 17 | 0 | 0 | 121 | — | 1 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 77 | 02-methods.tex:1380 | 2 | 68 | 0 | 0 | 383 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 78 | 02-methods.tex:1390 | 1 | 24 | 0 | 0 | 48 | — | 1 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 79 | 02-methods.tex:1394 | 1 | 24 | 0 | 0 | 65 | — | 0 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 80 | 02-methods.tex:1395 | 1 | 27 | 0 | 0 | 82 | — | 1 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 81 | 02-methods.tex:1465 | 1 | 30 | 0 | 0 | 698 | — | 1 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 82 | 03-derivations.tex:34 | 1 | 24 | 0 | 0 | 1670 | — | 1 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 83 | 03-derivations.tex:54 | 3 | 70 | 0 | 0 | 1778 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 84 | 03-derivations.tex:89 | 2 | 40 | 0 | 0 | 206 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 85 | 03-derivations.tex:125 | 2 | 46 | 0 | 0 | 196 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 86 | 03-derivations.tex:200 | 2 | 32 | 0 | 0 | 526 | — | 0 | ALONE-PROSE | inline | MUST inline | MUST inline | own-line-src→inline | own-line-src→inline |
| 87 | 03-derivations.tex:205 | 1 | 16 | 39 | 0 | 539 | — | 0 | ALONE-PROSE | inline | MUST inline | MUST inline | own-line-src→inline | own-line-src→inline |
| 88 | 03-derivations.tex:220 | 1 | 20 | 0 | 0 | 701 | — | 1 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 89 | 03-derivations.tex:222 | 2 | 38 | 0 | 0 | 704 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 90 | 03-derivations.tex:235 | 2 | 47 | 0 | 0 | 49 | — | 1 | ALONE-CLOSER | block | MUST inline | MUST own-line | own-line-src→inline | — |
| 91 | 03-derivations.tex:285 | 2 | 53 | 0 | 0 | 430 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 92 | 03-derivations.tex:307 | 2 | 43 | 0 | 0 | 147 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 93 | 03-derivations.tex:316 | 1 | 12 | 0 | 0 | 61 | — | 0 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 94 | 03-derivations.tex:371 | 4 | 45 | 0 | 0 | 408 | — | 0 | MIDLINE | inline | MUST own-line | MUST own-line | inline-src→own-line | inline-src→own-line |
| 95 | 03-derivations.tex:382 | 2 | 33 | 0 | 0 | 481 | — | 1 | ALONE-CLOSER | block | MUST inline | MUST own-line | own-line-src→inline | — |
| 96 | 03-derivations.tex:384 | 4 | 59 | 0 | 0 | 0 | — | 0 | ALONE-CLOSER | block | MUST inline | MUST own-line | own-line-src→inline | — |
| 97 | 03-derivations.tex:409 | 3 | 67 | 0 | 0 | 182 | 191 | 0 | MIDLINE | inline | MUST own-line | MUST own-line | inline-src→own-line | inline-src→own-line |
| 98 | 03-derivations.tex:417 | 11 | 183 | 0 | 0 | 235 | — | 0 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 99 | 03-derivations.tex:443 | 3 | 67 | 0 | 0 | 160 | — | 0 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 100 | 03-derivations.tex:478 | 1 | 19 | 0 | 0 | 228 | — | 1 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 101 | 03-derivations.tex:512 | 1 | 13 | 0 | 0 | 477 | — | 1 | ALONE-CLOSER | inline | MUST inline | MUST inline | own-line-src→inline | own-line-src→inline |
| 102 | 03-derivations.tex:522 | 2 | 43 | 0 | 0 | 553 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 103 | 03-derivations.tex:565 | 1 | 24 | 6 | 0 | 304 | — | 0 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 104 | 03-derivations.tex:566 | 1 | 25 | 28 | 0 | 321 | — | 0 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 105 | 03-derivations.tex:602 | 3 | 46 | 0 | 0 | 635 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 106 | 03-derivations.tex:643 | 3 | 57 | 0 | 0 | 242 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 107 | 04-implications.tex:30 | 2 | 44 | 24 | 0 | 1571 | — | 0 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 108 | 04-implications.tex:31 | 2 | 39 | 12 | 0 | 1591 | — | 0 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 109 | 04-implications.tex:80 | 1 | 25 | 0 | 0 | 2105 | — | 0 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 110 | 04-implications.tex:92 | 2 | 48 | 0 | 0 | 2184 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 111 | 04-implications.tex:104 | 4 | 68 | 0 | 0 | 124 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 112 | 04-implications.tex:107 | 1 | 20 | 0 | 0 | 17 | 27 | 0 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 113 | 04-implications.tex:112 | 3 | 46 | 0 | 0 | 50 | — | 1 | ALONE-CLOSER | block | MUST inline | MUST own-line | own-line-src→inline | — |
| 114 | 04-implications.tex:123 | 4 | 68 | 0 | 0 | 69 | — | 1 | ALONE-CLOSER | block | MUST inline | MUST own-line | own-line-src→inline | — |
| 115 | 04-implications.tex:131 | 2 | 27 | 0 | 0 | 52 | — | 1 | ALONE-CLOSER | block | MUST inline | MUST own-line | own-line-src→inline | — |
| 116 | 04-implications.tex:140 | 2 | 27 | 0 | 0 | 75 | — | 0 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 117 | 04-implications.tex:145 | 1 | 19 | 0 | 0 | 140 | — | 1 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 118 | 04-implications.tex:170 | 1 | 10 | 5 | 0 | 424 | — | 0 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 119 | 04-implications.tex:185 | 3 | 53 | 0 | 0 | 549 | — | 0 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 120 | 04-implications.tex:214 | 1 | 23 | 0 | 0 | 274 | — | 1 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 121 | 04-implications.tex:218 | 1 | 18 | 0 | 0 | 306 | — | 1 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 122 | 04-implications.tex:224 | 2 | 48 | 14 | 0 | 353 | — | 0 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 123 | 04-implications.tex:227 | 2 | 36 | 0 | 0 | 377 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 124 | 04-implications.tex:287 | 2 | 52 | 10 | 0 | 405 | — | 0 | LINE-END | inline | MUST inline | MUST inline | — | — |
| 125 | 04-implications.tex:308 | 1 | 19 | 20 | 0 | 603 | — | 0 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 126 | 04-implications.tex:326 | 1 | 12 | 0 | 0 | 681 | — | 0 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 127 | 04-implications.tex:326 | 1 | 17 | 18 | 0 | 689 | — | 0 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 128 | 04-implications.tex:343 | 3 | 67 | 0 | 0 | 824 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 129 | 04-implications.tex:349 | 4 | 79 | 0 | 0 | 37 | — | 1 | ALONE-CLOSER | block | MUST inline | MUST own-line | own-line-src→inline | — |
| 130 | 04-implications.tex:357 | 2 | 39 | 0 | 0 | 60 | — | 1 | ALONE-CLOSER | block | MUST inline | MUST own-line | own-line-src→inline | — |
| 131 | 04-implications.tex:361 | 1 | 19 | 0 | 0 | 35 | — | 1 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 132 | 04-implications.tex:381 | 1 | 24 | 0 | 0 | 183 | — | 1 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 133 | 04-implications.tex:426 | 2 | 31 | 0 | 0 | 493 | — | 1 | ALONE-CLOSER | block | MUST inline | MUST own-line | own-line-src→inline | — |
| 134 | 04-implications.tex:435 | 1 | 24 | 0 | 0 | 76 | — | 1 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 135 | 04-implications.tex:443 | 1 | 23 | 0 | 0 | 103 | — | 1 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 136 | 04-implications.tex:458 | 1 | 24 | 0 | 0 | 169 | — | 1 | ALONE-CLOSER | inline | MUST inline | MUST inline | own-line-src→inline | own-line-src→inline |
| 137 | 04-implications.tex:481 | 2 | 40 | 0 | 0 | 299 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 138 | 04-implications.tex:495 | 1 | 23 | 0 | 0 | 85 | — | 0 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 139 | 04-implications.tex:498 | 1 | 29 | 0 | 0 | 131 | — | 1 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 140 | 04-implications.tex:510 | 3 | 40 | 0 | 0 | 200 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 141 | 04-implications.tex:526 | 1 | 16 | 0 | 0 | 118 | — | 0 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 142 | 04-implications.tex:536 | 1 | 38 | 14 | 0 | 196 | — | 0 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 143 | 04-implications.tex:541 | 2 | 39 | 0 | 0 | 246 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 144 | 04-implications.tex:545 | 1 | 26 | 10 | 0 | 16 | — | 0 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 145 | 04-implications.tex:546 | 1 | 24 | 0 | 0 | 33 | — | 0 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 146 | 04-implications.tex:555 | 2 | 34 | 0 | 0 | 109 | — | 1 | ALONE-CLOSER | block | MUST inline | MUST own-line | own-line-src→inline | — |
| 147 | 04-implications.tex:559 | 1 | 3 | 1 | 0 | 17 | — | 0 | MIDLINE | inline | UNDECIDABLE | UNDECIDABLE | — | — |
| 148 | 04-implications.tex:589 | 1 | 19 | 0 | 0 | 297 | — | 1 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 149 | 04-implications.tex:591 | 2 | 39 | 0 | 0 | 302 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 150 | 04-implications.tex:601 | 1 | 8 | 0 | 0 | 34 | — | 1 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 151 | 04-implications.tex:616 | 7 | 90 | 0 | 0 | 147 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 152 | 04-implications.tex:629 | 3 | 43 | 0 | 0 | 86 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 153 | 04-implications.tex:653 | 7 | 136 | 0 | 0 | 191 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 154 | 04-implications.tex:656 | 1 | 18 | 3 | 0 | 24 | — | 0 | LINE-END | inline | MUST inline | MUST inline | — | — |
| 155 | 04-implications.tex:658 | 1 | 19 | 15 | 0 | 47 | — | 0 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 156 | 04-implications.tex:667 | 1 | 9 | 0 | 0 | 278 | — | 0 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 157 | 04-implications.tex:675 | 1 | 23 | 0 | 0 | 494 | — | 1 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 158 | 04-implications.tex:677 | 5 | 82 | 0 | 0 | 499 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 159 | 04-implications.tex:688 | 1 | 17 | 0 | 0 | 86 | 104 | 0 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 160 | 04-implications.tex:758 | 1 | 22 | 0 | 0 | 668 | — | 1 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 161 | 04-implications.tex:760 | 11 | 204 | 0 | 0 | 672 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 162 | 04-implications.tex:787 | 3 | 74 | 0 | 0 | 205 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 163 | 04-implications.tex:1053 | 1 | 23 | 0 | 0 | 1940 | — | 0 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 164 | 04-implications.tex:1054 | 1 | 19 | 0 | 0 | 1948 | — | 1 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 165 | 04-implications.tex:1083 | 2 | 25 | 0 | 0 | 2225 | — | 1 | ALONE-CLOSER | block | MUST inline | MUST own-line | own-line-src→inline | — |
| 166 | 04-implications.tex:1100 | 4 | 79 | 0 | 0 | 96 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 167 | 04-implications.tex:1117 | 2 | 51 | 0 | 0 | 116 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 168 | 04-implications.tex:1147 | 5 | 99 | 0 | 0 | 168 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 169 | 04-implications.tex:1172 | 3 | 38 | 0 | 0 | 201 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 170 | 04-implications.tex:1190 | 6 | 141 | 0 | 0 | 139 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 171 | 04-implications.tex:1202 | 2 | 54 | 0 | 0 | 56 | — | 1 | ALONE-CLOSER | block | MUST inline | MUST own-line | own-line-src→inline | — |
| 172 | 04-implications.tex:1212 | 3 | 43 | 0 | 0 | 42 | — | 1 | ALONE-CLOSER | block | MUST inline | MUST own-line | own-line-src→inline | — |
| 173 | 04-implications.tex:1224 | 3 | 49 | 0 | 0 | 75 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 174 | 04-implications.tex:1240 | 3 | 73 | 0 | 0 | 121 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 175 | 04-implications.tex:1268 | 2 | 39 | 0 | 0 | 209 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 176 | 04-implications.tex:1289 | 2 | 39 | 0 | 0 | 143 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 177 | 04-implications.tex:1301 | 2 | 36 | 0 | 0 | 46 | — | 1 | ALONE-CLOSER | block | MUST inline | MUST own-line | own-line-src→inline | — |
| 178 | 04-implications.tex:1329 | 2 | 33 | 0 | 0 | 159 | — | 1 | ALONE-CLOSER | block | MUST inline | MUST own-line | own-line-src→inline | — |
| 179 | 04-implications.tex:1342 | 4 | 98 | 0 | 0 | 76 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 180 | 04-implications.tex:1357 | 4 | 78 | 0 | 0 | 71 | — | 1 | ALONE-CLOSER | block | MUST inline | MUST own-line | own-line-src→inline | — |
| 181 | 04-implications.tex:1387 | 4 | 114 | 0 | 0 | 139 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 182 | 04-implications.tex:1416 | 1 | 13 | 0 | 0 | 209 | — | 1 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 183 | 04-implications.tex:1434 | 1 | 19 | 0 | 0 | 284 | — | 1 | ALONE-CLOSER | inline | MUST inline | MUST inline | own-line-src→inline | own-line-src→inline |
| 184 | 04-implications.tex:1473 | 9 | 201 | 0 | 0 | 521 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 185 | 04-implications.tex:1510 | 3 | 71 | 0 | 0 | 311 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 186 | 04-implications.tex:1528 | 5 | 125 | 0 | 0 | 157 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 187 | 04-implications.tex:1544 | 3 | 75 | 0 | 0 | 98 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 188 | 04-implications.tex:1550 | 1 | 13 | 0 | 0 | 36 | — | 1 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 189 | 04-implications.tex:1556 | 1 | 22 | 0 | 0 | 89 | — | 1 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 190 | 04-implications.tex:1571 | 1 | 21 | 0 | 0 | 189 | — | 1 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 191 | 04-implications.tex:1573 | 2 | 53 | 0 | 0 | 193 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 192 | 04-implications.tex:1595 | 1 | 23 | 3 | 0 | 154 | — | 0 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 193 | 04-implications.tex:1603 | 1 | 22 | 5 | 0 | 201 | — | 0 | LINE-END | inline | MUST inline | MUST inline | — | — |
| 194 | 04-implications.tex:1627 | 4 | 81 | 0 | 0 | 395 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 195 | 04-implications.tex:1633 | 4 | 88 | 0 | 0 | 99 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 196 | 04-implications.tex:1644 | 5 | 135 | 0 | 0 | 207 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 197 | 04-implications.tex:1650 | 3 | 52 | 0 | 0 | 79 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 198 | 04-implications.tex:1655 | 1 | 9 | 0 | 0 | 108 | — | 1 | LINE-END | inline | MUST inline | MUST inline | — | — |
| 199 | 04-implications.tex:1661 | 2 | 28 | 0 | 0 | 218 | — | 1 | ALONE-CLOSER | block | MUST inline | MUST own-line | own-line-src→inline | — |
| 200 | 04-implications.tex:1735 | 3 | 67 | 0 | 0 | 496 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 201 | 04-implications.tex:1751 | 1 | 26 | 0 | 0 | 109 | — | 1 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 202 | 04-implications.tex:1753 | 4 | 77 | 0 | 0 | 113 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 203 | 04-implications.tex:1762 | 1 | 19 | 0 | 0 | 58 | — | 1 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 204 | 04-implications.tex:1770 | 9 | 206 | 0 | 0 | 115 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 205 | 04-implications.tex:1776 | 4 | 74 | 0 | 0 | 24 | — | 1 | ALONE-CLOSER | block | MUST inline | MUST own-line | own-line-src→inline | — |
| 206 | 04-implications.tex:1813 | 3 | 46 | 0 | 0 | 351 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 207 | 04-implications.tex:1852 | 3 | 58 | 0 | 0 | 252 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 208 | 05-discussion.tex:94 | 1 | 14 | 0 | 0 | 4063 | — | 0 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 209 | 06-conclusions.tex:32 | 1 | 3 | 0 | 0 | 7463 | — | 0 | MIDLINE | inline | UNDECIDABLE | UNDECIDABLE | — | — |
| 210 | 06-conclusions.tex:32 | 1 | 3 | 1 | 0 | 7464 | — | 0 | MIDLINE | inline | UNDECIDABLE | UNDECIDABLE | — | — |
| 211 | appendix.tex:6 | 1 | 3 | 24 | 0 | 8265 | — | 0 | MIDLINE | inline | UNDECIDABLE | UNDECIDABLE | — | — |
| 212 | appendix.tex:39 | 1 | 38 | 0 | 0 | 8610 | — | 1 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 213 | appendix.tex:99 | 1 | 27 | 0 | 0 | 9177 | — | 1 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 214 | appendix.tex:202 | 2 | 43 | 0 | 0 | 10047 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 215 | appendix.tex:231 | 5 | 91 | 0 | 0 | 174 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 216 | appendix.tex:252 | 1 | 15 | 0 | 0 | 149 | — | 0 | MIDLINE | inline | MUST inline | MUST inline | — | — |
| 217 | appendix.tex:267 | 3 | 75 | 0 | 0 | 292 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 218 | appendix.tex:269 | 2 | 35 | 0 | 0 | 0 | — | 1 | ALONE-CLOSER | block | MUST inline | MUST own-line | own-line-src→inline | — |
| 219 | appendix.tex:280 | 1 | 14 | 18 | 0 | 102 | — | 0 | LINE-END | inline | MUST inline | MUST inline | — | — |
| 220 | appendix.tex:287 | 4 | 96 | 0 | 0 | 166 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 221 | appendix.tex:309 | 1 | 15 | 0 | 0 | 100 | — | 1 | LINE-END | inline | MUST inline | MUST inline | — | — |
| 222 | appendix.tex:321 | 2 | 43 | 0 | 0 | 172 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |
| 223 | appendix.tex:345 | 7 | 136 | 0 | 0 | 182 | — | 1 | ALONE-CLOSER | block | MUST own-line | MUST own-line | — | — |

