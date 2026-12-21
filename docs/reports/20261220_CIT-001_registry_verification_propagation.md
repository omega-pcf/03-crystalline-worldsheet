# CIT-001 — Registry verification of the 121 records: the propagation wave's live pass and its 52 findings

| Field | Value |
|---|---|
| **id** | `CIT-001` |
| **title** | Registry verification of the 121 records: the propagation wave's live pass and its 52 findings |
| **status** | applied |
| **date** | 2026-12-20 |
| **version** | 1.0 |
| **repository** | `03-crystalline-worldsheet` at the wave head of `wave/q7-propagation` |

**Scope.** The findings of ONE live pass of
`scripts/tasks/verify-citations.ts --live` over all 121 records of
`citation.csl.json`, run by the propagation wave that carries the
verification process from `08-sp-clock` to this repository. The report
itemises every row the pass made a FINDING (24 `MISMATCH`, 25
`NO-DOI-CANDIDATE`, 3 `UNRESOLVED`) with the register's own values
quoted, so that the stamped clauses of those rows read
`discrepancy reported (CIT-001)`. No record field was edited by this
wave: the only change to `citation.csl.json` is the embedded clause. The
44 `MATCH` rows carry `fields match` and the 25 `NO-DOI-NEGATIVE` rows
carry `no DOI record (negative title search)`; neither is itemised here.

## Method

- Resolve: a `10.5281`/`10.48550` DOI at DataCite, every other `10.x` DOI
  at Crossref, a record with no DOI to the negative title search (both
  routes are the script's own; one request per 1.1 s, one retry, a 900 s
  runtime budget, every record answered — 0 blocked).
- Compare field by field: `title`, `author` family sequence, `issued`
  year, `container-title`, `volume`/`issue`/`page`, `type` through the
  closed Crossref→CSL map; case and punctuation are representation.
- The `donsetch search` second path over the no-DOI rows was NOT run by
  this wave (the tool is not available in this session); the two
  in-script routes are the ones quoted in the pass's own table, and the
  second path stays open as an open item, without affecting any clause.

## Counts

| Quantity | Value |
|---|---|
| records verified | 121 of 121 |
| records with a DOI | 71 — 44 `MATCH`, 24 `MISMATCH`, 3 `UNRESOLVED` |
| records without a DOI | 50 — 25 `NO-DOI-NEGATIVE`, 25 `NO-DOI-CANDIDATE` |
| `MISMATCH` (finding) | **24** |
| `NO-DOI-CANDIDATE` (finding) | **25** |
| `UNRESOLVED` (finding) | **3** |
| `BLOCKED` | 0 |
| records edited by this wave | 0 — report, never fix |

## The 52 findings, with the register's own values

| key | verdict | authority | finding |
|---|---|---|---|
| `Maldacena98` | MISMATCH | https://api.crossref.org/works/10.1023/A%3A1026654312961 | issued: record "1998" vs registry "1999 (published-print/issued), 2003 (created)" (no registry year equals the record); container-title: record "Advances in Theoretical and Mathematical Physics" vs registry "International Journal of Theoretical Physics" (different venue); volume: record "2" vs registry "38"; page: record "231" vs registry "1113-1133" |
| `CLPW22` | NO-DOI-CANDIDATE | https://api.crossref.org/works?query.bibliographic=An%20algebra%20of%20observables%20for%20de%20Sitter%20space&rows=5&select=DOI,title,author,issued,container-title,page,volume,issue ; https://api.datacite.org/dois?query=An%20algebra%20of%20observables%20for%20de%20Sitter%20space&page[size]=5 | candidate: Crossref 10.1007/jhep02(2023)082 — report, never auto-add |
| `BoussoSusskind11` | MISMATCH | https://api.crossref.org/works/10.1103/PhysRevD.85.045007 | title: record "The multiverse interpretation of quantum mechanics" vs registry "Multiverse interpretation of quantum mechanics" (one title contains the other (truncation or extension)) |
| `lawvere69` | MISMATCH | https://api.crossref.org/works/10.1007/BFb0080769 | type: record "article-journal" vs registry "book-chapter → chapter" |
| `martinlof75` | NO-DOI-CANDIDATE | https://api.crossref.org/works?query.bibliographic=An%20intuitionistic%20theory%20of%20types%3A%20predicative%20part&rows=5&select=DOI,title,author,issued,container-title,page,volume,issue ; https://api.datacite.org/dois?query=An%20intuitionistic%20theory%20of%20types%3A%20predicative%20part&page[size]=5 | candidate: Crossref 10.1016/s0049-237x(08)71945-1 — report, never auto-add |
| `russell08` | MISMATCH | https://api.crossref.org/works/10.2307/2272708 | title: record "Mathematical logic as based on the theory of types" vs registry "Bertrand Russell. Mathematical logic as based on the theory of types. A reprint of the first five sections of 111<i>16</i>. Contemporary readings in logical theory, edited by Irving M. Copi and James A. Gould, The Macmillan Company, New York, and Collier-Macmillan Limited, London, 1967, pp. 135–153." (one title contains the other (truncation or extension)); author: record "russell" vs registry "church" (names differ); issued: record "1908" vs registry "1974 (published-print/issued), 2014 (published-online), 2006 (created)" (no registry year equals the record); container-title: record "American Journal of Mathematics" vs registry "Journal of Symbolic Logic" (different venue); volume: record "30" vs registry "39"; page: record "222" vs registry "356-356" |
| `manin04` | NO-DOI-CANDIDATE | https://api.crossref.org/works?query.bibliographic=Real%20multiplication%20and%20noncommutative%20geometry%20(ein%20Alterstraum)&rows=5&select=DOI,title,author,issued,container-title,page,volume,issue ; https://api.datacite.org/dois?query=Real%20multiplication%20and%20noncommutative%20geometry%20(ein%20Alterstraum)&page[size]=5 | candidate: Crossref 10.1007/978-3-642-18908-1_23 — report, never auto-add |
| `Elvang2026` | NO-DOI-CANDIDATE | https://api.crossref.org/works?query.bibliographic=String%20theory%20from%20maximal%20supersymmetry&rows=5&select=DOI,title,author,issued,container-title,page,volume,issue ; https://api.datacite.org/dois?query=String%20theory%20from%20maximal%20supersymmetry&page[size]=5 | candidate: Crossref 10.1007/jhep07(2026)105 — report, never auto-add |
| `Veneziano` | MISMATCH | https://api.crossref.org/works/10.1007/BF02824451 | title: record "Construction of a crossing-symmetric, Regge-behaved amplitude for linearly rising trajectories" vs registry "Construction of a crossing-simmetric, Regge-behaved amplitude for linearly rising trajectories" (wording differs) |
| `LaportaRemiddi96` | MISMATCH | https://api.crossref.org/works/10.1016/0370-2693(96)00439-X | title: record "The analytical value of the electron (g-2) at order α³ in QED" vs registry "The analytical value of the electron (g − 2) at order α3 in QED" (wording differs) |
| `HartnollYang25` | NO-DOI-CANDIDATE | https://api.crossref.org/works?query.bibliographic=The%20conformal%20primon%20gas%20at%20the%20end%20of%20time&rows=5&select=DOI,title,author,issued,container-title,page,volume,issue ; https://api.datacite.org/dois?query=The%20conformal%20primon%20gas%20at%20the%20end%20of%20time&page[size]=5 | candidate: Crossref 10.1007/jhep07(2025)281, DataCite 10.48550/arxiv.2502.02661 — report, never auto-add |
| `DeClerckHartnollYang25` | NO-DOI-CANDIDATE | https://api.crossref.org/works?query.bibliographic=Wheeler%E2%80%93DeWitt%20wavefunctions%20for%205d%20BKL%20dynamics%2C%20automorphic%20L-functions%20and%20complex%20primon%20gases&rows=5&select=DOI,title,author,issued,container-title,page,volume,issue ; https://api.datacite.org/dois?query=Wheeler%E2%80%93DeWitt%20wavefunctions%20for%205d%20BKL%20dynamics%2C%20automorphic%20L-functions%20and%20complex%20primon%20gases&page[size]=5 | candidate: Crossref 10.1007/jhep11(2025)160, DataCite 10.48550/arxiv.2507.08788 — report, never auto-add |
| `Julia90` | NO-DOI-CANDIDATE | https://api.crossref.org/works?query.bibliographic=Statistical%20theory%20of%20numbers&rows=5&select=DOI,title,author,issued,container-title,page,volume,issue ; https://api.datacite.org/dois?query=Statistical%20theory%20of%20numbers&page[size]=5 | candidate: Crossref 10.1007/978-3-642-75405-0_30 — report, never auto-add |
| `Odlyzko87` | NO-DOI-CANDIDATE | https://api.crossref.org/works?query.bibliographic=On%20the%20distribution%20of%20spacings%20between%20zeros%20of%20the%20zeta%20function&rows=5&select=DOI,title,author,issued,container-title,page,volume,issue ; https://api.datacite.org/dois?query=On%20the%20distribution%20of%20spacings%20between%20zeros%20of%20the%20zeta%20function&page[size]=5 | candidate: Crossref 10.1090/s0025-5718-1987-0866115-0 — report, never auto-add |
| `buium05` | NO-DOI-CANDIDATE | https://api.crossref.org/works?query.bibliographic=Arithmetic%20Differential%20Equations&rows=5&select=DOI,title,author,issued,container-title,page,volume,issue ; https://api.datacite.org/dois?query=Arithmetic%20Differential%20Equations&page[size]=5 | candidate: Crossref 10.1090/surv/118 — report, never auto-add |
| `Jagannathan2021` | NO-DOI-CANDIDATE | https://api.crossref.org/works?query.bibliographic=The%20Fibonacci%20quasicrystal%3A%20case%20study%20of%20hidden%20dimensions%20and%20multifractality&rows=5&select=DOI,title,author,issued,container-title,page,volume,issue ; https://api.datacite.org/dois?query=The%20Fibonacci%20quasicrystal%3A%20case%20study%20of%20hidden%20dimensions%20and%20multifractality&page[size]=5 | candidate: Crossref 10.1103/revmodphys.93.045001 — report, never auto-add |
| `Jedrkiewicz2018` | NO-DOI-CANDIDATE | https://api.crossref.org/works?query.bibliographic=Golden%20Ratio%20Gain%20Enhancement%20in%20Coherently%20Coupled%20Parametric%20Processes&rows=5&select=DOI,title,author,issued,container-title,page,volume,issue ; https://api.datacite.org/dois?query=Golden%20Ratio%20Gain%20Enhancement%20in%20Coherently%20Coupled%20Parametric%20Processes&page[size]=5 | candidate: Crossref 10.1038/s41598-018-30014-7 — report, never auto-add |
| `Sonnino2024` | NO-DOI-CANDIDATE | https://api.crossref.org/works?query.bibliographic=The%20golden%20ratio%20family%20of%20extremal%20Kerr%E2%80%93Newman%20black%20holes%20and%20its%20implications%20for%20the%20cosmological%20constant&rows=5&select=DOI,title,author,issued,container-title,page,volume,issue ; https://api.datacite.org/dois?query=The%20golden%20ratio%20family%20of%20extremal%20Kerr%E2%80%93Newman%20black%20holes%20and%20its%20implications%20for%20the%20cosmological%20constant&page[size]=5 | candidate: Crossref 10.3390/axioms13120862 — report, never auto-add |
| `gonzalez26oddzeta` | MISMATCH | https://api.datacite.org/dois/10.5281/zenodo.19492791 | title: record "Odd Zeta Values from the PCF Torus: φ and π as Arithmetic-Geometric Sources" vs registry "Odd Zeta Values from Pentagonal 𝔽₁-Descent: a Λ-structure on ℤ[φ], the character χ₅, and the zeta function" (wording differs) |
| `Kiely26` | NO-DOI-CANDIDATE | https://api.crossref.org/works?query.bibliographic=Metrological%20approach%20to%20the%20emergence%20of%20classical%20objectivity&rows=5&select=DOI,title,author,issued,container-title,page,volume,issue ; https://api.datacite.org/dois?query=Metrological%20approach%20to%20the%20emergence%20of%20classical%20objectivity&page[size]=5 | candidate: Crossref 10.1103/hn78-7xx3 — report, never auto-add |
| `Jacobson1995` | NO-DOI-CANDIDATE | https://api.crossref.org/works?query.bibliographic=Thermodynamics%20of%20spacetime%3A%20the%20Einstein%20equation%20of%20state&rows=5&select=DOI,title,author,issued,container-title,page,volume,issue ; https://api.datacite.org/dois?query=Thermodynamics%20of%20spacetime%3A%20the%20Einstein%20equation%20of%20state&page[size]=5 | candidate: Crossref 10.1103/physrevlett.75.1260 — report, never auto-add |
| `Jacobson2016` | NO-DOI-CANDIDATE | https://api.crossref.org/works?query.bibliographic=Entanglement%20equilibrium%20and%20the%20Einstein%20equation&rows=5&select=DOI,title,author,issued,container-title,page,volume,issue ; https://api.datacite.org/dois?query=Entanglement%20equilibrium%20and%20the%20Einstein%20equation&page[size]=5 | candidate: Crossref 10.1103/physrevlett.116.201101 — report, never auto-add |
| `Verlinde2011` | NO-DOI-CANDIDATE | https://api.crossref.org/works?query.bibliographic=On%20the%20origin%20of%20gravity%20and%20the%20laws%20of%20Newton&rows=5&select=DOI,title,author,issued,container-title,page,volume,issue ; https://api.datacite.org/dois?query=On%20the%20origin%20of%20gravity%20and%20the%20laws%20of%20Newton&page[size]=5 | candidate: Crossref 10.1007/jhep04(2011)029 — report, never auto-add |
| `Verlinde2017` | NO-DOI-CANDIDATE | https://api.crossref.org/works?query.bibliographic=Emergent%20gravity%20and%20the%20dark%20universe&rows=5&select=DOI,title,author,issued,container-title,page,volume,issue ; https://api.datacite.org/dois?query=Emergent%20gravity%20and%20the%20dark%20universe&page[size]=5 | candidate: Crossref 10.21468/scipostphys.2.3.016 — report, never auto-add |
| `Huerta2019emerge` | NO-DOI-CANDIDATE | https://api.crossref.org/works?query.bibliographic=How%20space-times%20emerge%20from%20the%20superpoint&rows=5&select=DOI,title,author,issued,container-title,page,volume,issue ; https://api.datacite.org/dois?query=How%20space-times%20emerge%20from%20the%20superpoint&page[size]=5 | candidate: Crossref 10.1002/prop.201910009, DataCite 10.48550/arxiv.1903.02822 — report, never auto-add |
| `FiorenzaSatiSchreiber15` | NO-DOI-CANDIDATE | https://api.crossref.org/works?query.bibliographic=Super%20Lie%20n-algebra%20extensions%2C%20higher%20WZW%20models%20and%20super%20p-branes%20with%20tensor%20multiplet%20fields&rows=5&select=DOI,title,author,issued,container-title,page,volume,issue ; https://api.datacite.org/dois?query=Super%20Lie%20n-algebra%20extensions%2C%20higher%20WZW%20models%20and%20super%20p-branes%20with%20tensor%20multiplet%20fields&page[size]=5 | candidate: Crossref 10.1142/s0219887815500188 — report, never auto-add |
| `lawvere96unity` | NO-DOI-CANDIDATE | https://api.crossref.org/works?query.bibliographic=Unity%20and%20identity%20of%20opposites%20in%20calculus%20and%20physics&rows=5&select=DOI,title,author,issued,container-title,page,volume,issue ; https://api.datacite.org/dois?query=Unity%20and%20identity%20of%20opposites%20in%20calculus%20and%20physics&page[size]=5 | candidate: Crossref 10.1007/bf00122250 — report, never auto-add |
| `Gilbert19` | MISMATCH | https://api.crossref.org/works/10.1145/3290316 | page: record "3:1" vs registry "1-28"; type: record "paper-conference" vs registry "journal-article → article-journal" |
| `deMouraUllrich21` | MISMATCH | https://api.crossref.org/works/10.1007/978-3-030-79876-5_37 | author: record "de moura; ullrich" vs registry "moura; ullrich" (names differ); type: record "article-journal" vs registry "book-chapter → chapter" |
| `Schreiber13cohesive` | MISMATCH | https://api.datacite.org/dois/10.48550/arXiv.1310.7930 | title: record "Differential cohomology in a cohesive ∞-topos" vs registry "Differential cohomology in a cohesive infinity-topos" (wording differs) |
| `Oberarzbacher2013` | NO-DOI-CANDIDATE | https://api.crossref.org/works?query.bibliographic=Los%20postulados%20b%C3%A1sicos%20de%20la%20filosof%C3%ADa%20no-dualista%20del%20Shaivismo%20de%20Cachemira&rows=5&select=DOI,title,author,issued,container-title,page,volume,issue ; https://api.datacite.org/dois?query=Los%20postulados%20b%C3%A1sicos%20de%20la%20filosof%C3%ADa%20no-dualista%20del%20Shaivismo%20de%20Cachemira&page[size]=5 | candidate: Crossref 10.5347/01856383.0104.000196509 — report, never auto-add |
| `Santos2020` | MISMATCH | https://api.crossref.org/works/10.14195/1984-249X_28_4 | author: record "dos santos" vs registry "santos" (names differ) |
| `MaldacenaSusskind13` | NO-DOI-CANDIDATE | https://api.crossref.org/works?query.bibliographic=Cool%20horizons%20for%20entangled%20black%20holes&rows=5&select=DOI,title,author,issued,container-title,page,volume,issue ; https://api.datacite.org/dois?query=Cool%20horizons%20for%20entangled%20black%20holes&page[size]=5 | candidate: Crossref 10.1002/prop.201300020 — report, never auto-add |
| `AMPS13` | NO-DOI-CANDIDATE | https://api.crossref.org/works?query.bibliographic=Black%20holes%3A%20complementarity%20or%20firewalls%3F&rows=5&select=DOI,title,author,issued,container-title,page,volume,issue ; https://api.datacite.org/dois?query=Black%20holes%3A%20complementarity%20or%20firewalls%3F&page[size]=5 | candidate: Crossref 10.1007/jhep02(2013)062 — report, never auto-add |
| `KT00` | MISMATCH | https://api.crossref.org/works/10.1016/S0550-3213(00)00206-6 | title: record "Gravity duals of supersymmetric $SU(N)\times SU(N+M)$ gauge theories" vs registry "Gravity duals of supersymmetric gauge theories" (wording differs) |
| `Jacobi1829` | NO-DOI-CANDIDATE | https://api.crossref.org/works?query.bibliographic=Fundamenta%20nova%20theoriae%20functionum%20ellipticarum&rows=5&select=DOI,title,author,issued,container-title,page,volume,issue ; https://api.datacite.org/dois?query=Fundamenta%20nova%20theoriae%20functionum%20ellipticarum&page[size]=5 | candidate: DataCite 10.14463/gbv:1004939485, DataCite 10.3931/e-rara-3926 — report, never auto-add |
| `ConnesConsaniSite` | MISMATCH | https://api.crossref.org/works/10.1016/j.crma.2014.07.009 | container-title: record "Comptes Rendus Mathematique" vs registry "Comptes Rendus. Mathématique" (different venue); page: record "965--969" vs registry "971-975" |
| `LopezPenaLorscheid` | MISMATCH | https://api.crossref.org/works/10.1007/s00209-009-0638-0 | title: record "Torified varieties and their geometries over 𝔽₁" vs registry "Torified varieties and their geometries over $${\mathbb{F}_1}$$" (wording differs); page: record "605--643" vs registry "605-643" |
| `Israel66` | MISMATCH | https://api.crossref.org/works/10.1007/BF02710419 | page: record "1--14" vs registry "1-14" |
| `Frobenius1878` | NO-DOI-CANDIDATE | https://api.crossref.org/works?query.bibliographic=Ueber%20lineare%20Substitutionen%20und%20bilineare%20Formen&rows=5&select=DOI,title,author,issued,container-title,page,volume,issue ; https://api.datacite.org/dois?query=Ueber%20lineare%20Substitutionen%20und%20bilineare%20Formen&page[size]=5 | candidate: Crossref 10.1515/crelle-1878-18788403, Crossref 10.1515/crll.1878.84.1 — report, never auto-add |
| `AHL19` | MISMATCH | https://api.crossref.org/works/10.1007/JHEP02(2021)069 | issued: record "2019" vs registry "2021 (published-print/published-online/issued/created)" (no registry year equals the record); volume: record "02" vs registry "2021" |
| `ConwaySloane` | MISMATCH | https://api.crossref.org/works/10.1007/978-1-4757-6568-7 | issued: record "1988" vs registry "1999 (published-print/issued), 2013 (created)" (no registry year equals the record) |
| `FZ` | MISMATCH | https://api.crossref.org/works/10.1007/s00222-003-0302-y | page: record "63--121" vs registry "63-121" |
| `KodamaWilliams` | MISMATCH | https://api.crossref.org/works/10.1007/s00222-014-0506-3 | page: record "637--699" vs registry "637-699" |
| `Martin` | UNRESOLVED | https://api.crossref.org/works/10.1142/S0217751X09033232 | DOI does not resolve in the owning register — finding, never silently repaired |
| `OsterwalderSchrader` | MISMATCH | https://api.crossref.org/works/10.1007/BF01645738 | page: record "83--112" vs registry "83-112" |
| `Scott` | UNRESOLVED | https://api.crossref.org/works/10.1112/S0024611506015747 | DOI does not resolve in the owning register — finding, never silently repaired |
| `Viazovska` | MISMATCH | https://api.crossref.org/works/10.4007/annals.2017.185.3.7 | page: record "991--1015" vs registry "991-1015" |
| `Lucas1878` | MISMATCH | https://api.crossref.org/works/10.2307/2369311 | title: record "Théorie des fonctions numériques simplement périodiques" vs registry "Theorie des Fonctions Numeriques Simplement Periodiques. [Continued]" (wording differs); page: record "289" vs registry "197" |
| `Minkowski1896` | UNRESOLVED | https://api.crossref.org/works/10.1007/BF02417902 | DOI does not resolve in the owning register — finding, never silently repaired |
| `BisognanoWichmann75` | MISMATCH | https://api.crossref.org/works/10.1063/1.522599 | title: record "On the duality condition for a Hermitian scalar field" vs registry "From a ’’laboratory’’ Galilei−Hilbert bundle to an algebra of observables" (wording differs); author: record "bisognano; wichmann" vs registry "abbati; cirelli; gallone" (names differ); page: record "985" vs registry "929-937" |
| `Vaishnav25` | MISMATCH | https://api.crossref.org/works/10.1007/978-3-032-11176-0_13 | type: record "article-journal" vs registry "book-chapter → chapter" |

The rows are classified as the pass classified them, and none of them is
repaired here: the record stays exactly as cited, and the fix — if the
author rules on one — is a separate, explicit act. The three
`UNRESOLVED` rows are identifiers that do not resolve in their own
register, which the process treats as a material difference in its own
right.

## Disposition

- The 52 findings are stamped `Registry check: <Authority>, 2026-12-20;
  discrepancy reported (CIT-001).`; the 44 matches carry `fields match`
  and the 25 negative rows `no DOI record (negative title search)`;
  `pnpm run csl:verify` re-checks every clause offline.
- Open: the `donsetch search` second path over the 50 no-DOI rows; the
  author's rulings on the 52 findings — an unresolvable DOI is never
  repaired by a wave, and neither is a record whose title, author, year,
  venue or `type` the register disagrees with, nor a DOI candidate that
  is added only by his call.

---

## Related documents

- `docs/citations.md` §4 step 1 — the process this pass executes, named
  family-wide.
- `08-sp-clock` `docs/reports/20261220_CIT-002_61_record_registry_verification.md`
  — the first application of the process.


---

## Addendum (2026-12-21) — MATERIAL fixes applied

Applied on branch `wave/cit-material` under the operator's ruling on the
triage `CIT_TRIAGE_20261221`: every MATERIAL row of that triage is applied,
the `type` rows included at the triage's medium confidence, one rejection
noted below. The rows of this report stay untouched as the snapshot of the
pass; this section records the settlement.

| key | field | before | after | authority |
|---|---|---|---|---|
| `lawvere69` | type | `article-journal` | `chapter` | Crossref 10.1007/BFb0080769 (medium) |
| `russell08` | DOI | `10.2307/2272708` | `10.2307/2369948` | Crossref, 2026-12-21 |
| `gonzalez26oddzeta` | title | `Odd Zeta Values from the PCF Torus: φ and π as Arithmetic-Geometric Sources` | `Odd Zeta Values from Pentagonal 𝔽₁-Descent: a Λ-structure on ℤ[φ], the character χ₅, and the zeta function` | DataCite 10.5281/zenodo.19492791 + `02-odd-zeta` `package.json` description |
| `deMouraUllrich21` | type | `article-journal` | `chapter` | Crossref 10.1007/978-3-030-79876-5_37 (medium) |
| `ConnesConsaniSite` | page | `965--969` | `971-975` | Crossref 10.1016/j.crma.2014.07.009 |
| `AHL19` | issued | `2019` | `2021` | Crossref 10.1007/JHEP02(2021)069 |
| `Martin` | DOI | `10.1142/S0217751X09033232` | `10.48550/arXiv.hep-ph/9709356` | DataCite, 2026-12-21 (re-read: title `A Supersymmetry Primer`, creator Martin, Stephen P., 1997) |
| `Scott` | DOI | `10.1112/S0024611506015747` | `10.1112/S0024611505015571` | Crossref, 2026-12-21 |
| `Minkowski1896` | DOI | `10.1007/BF02417902` | **removed — no verified replacement** (second search below) | Crossref + DataCite, 2026-12-21 |
| `BisognanoWichmann75` | DOI | `10.1063/1.522599` | `10.1063/1.522605` | Crossref, 2026-12-21 |
| `Vaishnav25` | type | `article-journal` | `chapter` | Crossref 10.1007/978-3-032-11176-0_13 (medium) |

Registry-clause edits forced by the field edits (offline gate
`csl:verify`): `Martin`'s clause now names **DataCite** (its identifier moved
to a DataCite deposit) with the date of today's read of that deposit;
`Minkowski1896`'s clause became
`Registry check: Crossref and DataCite, 2026-12-21; no DOI record (negative title search).`
Both verdicts stay inside the closed vocabulary of
`scripts/tasks/verify-citations.ts`.

### Second search for `Minkowski1896` (2026-12-21)

The carried identifier was re-probed and the record's own title was queried
against every register reachable from this environment:

- **doi.org** — `10.1007/BF02417902` → HTTP 404 (unregistered).
- **Crossref** — `works?query.bibliographic=` on the record's title (no match;
  top rows are unrelated number-theory titles), `works?query.title=` on
  `Sur les proprietes des nombres entiers de la forme` (no match),
  `works?query.author=Minkowski&query.bibliographic=nombres entiers forme`
  restricted to 1890-1900 (0 results), and the journal's own deposit
  `journals/0001-5962/works` for 1892-1895 and 1895-1897: Crossref dates
  *Acta Mathematica* vol. 17 to **1893** (its pages 1-395, no Minkowski
  article at p. 243) and holds only two Minkowski articles for the journal —
  `10.1007/bf02402203` (1885) and `10.1007/bf02415501` (1902).
- **DataCite** — `dois?query=` on the exact title (0) and on
  `Minkowski nombres entiers forme` (0).
- **OpenAlex** — `filter=title.search:` on the title phrasings (0 hits); the
  author's works for 1895-1897 (4 records: `10.24033/asens.421`, the Numdam
  *Nouvelles Annales de Mathématiques* 15 (1896) 393-403 `…dérivées de
  l'intuition de l'espace`, and two zbMATH-only entries) — none is this work.
- **zbMATH** — `api.zbmath.org` answered HTTP 502 / timed out and `zbmath.org`
  answered HTTP 403: not reachable from this environment on 2026-12-21.
- **arXiv** — `export.arxiv.org/api/query` answered HTTP 429 on every attempt
  (rate-limited, not answered).
- **Semantic Scholar** — HTTP 429 on every attempt (rate-limited, not answered).
- **Web search (donsetch)** — exact-phrase search
  `"Sur les propriétés des nombres entiers de la forme" Minkowski` and
  `Minkowski "ax2 + by2 + cz2" 1896 "Acta Mathematica" volume 17 page 243`:
  no matching bibliographic record in any result.

No candidate for the same work surfaced, so the `DOI` field was removed and the
record is carried DOI-less. Two supporting observations from the same probes:
the identifier exists in no register, and the record's own volume/year pair
(vol. 17, 1896) disagrees with the register's dating of that volume (1893).

Derived artifacts were regenerated with `pnpm run metadata`
(`src/bibliography.bib` and `CITATION.cff` follow the records; `.zenodo.json`
moves only in the reference and related-identifier lines these records drive
and is byte-identical across regeneration runs). Gates after the edit:
`csl:check`, `csl:verify`, `selfcitations:check`, `preprint-notes:check`,
`type-check`, `test:build`, `manifest:check` and `verify` — all exit 0.

`inventory:check` (inside `validate`) fails here for a cause that predates
this wave: the checkout carries another session's uncommitted
`scripts/tasks/witness-inventory.ts`, whose definition-span exclusion
re-measures the census against the committed
`docs/generated/witness-inventory.md` (`\LeanInline` 3 → 0, `\witness`
501 → 500). Proven pre-existing on the pre-wave HEAD in a clean worktree at
HEAD: `pnpm run inventory:check` exits 0 there, and exits 1 as soon as that
one uncommitted script is copied in — no file this wave touched is an input
to the census. Nothing was pushed; the work is a local `--no-ff` merge of
`wave/cit-material`.
