# Literature survey: why the traditions divide (25 December 2026)

Not systematic: a handful of web and paper searches, and the primary texts already read for the
five doctrines (`Justification/`, `Baptism/`, `Eucharist/`, `Predestination/`, `Trinity/`).
“Full” means a text was read, “abstract” or “summary” that only that was seen, “not read” that
nothing of it was seen.

The primary texts were read in English, in the translations named in each doctrine's
`literature.md`; the texts read for this page are those listed under Texts, read in full, in the
English of bookofconcord.org (translation not named). Most secondary sources were seen only as
summaries or abstracts, as marked.

## The question

`docs/chat-2.md` asks whether a minimal set of axioms explains why Christianity fragmented into
its major traditions. Here that is made exact on what was read: the 23 atoms on which two
traditions' documents disagree, and how few independent yes-or-no premises can express all of the
disagreements (`Fragmentation/Roots.lean`). It says nothing of the history of how the splits came
about, of the many traditions not bundled, or of what is not in the documents read.

## Readings of the question

- **One cause, authority.** That the divisions follow the question of what binds beyond
  scripture is Gregory's thesis in *The Unintended Reformation*, as reviewers state it: unresolved
  doctrinal disagreement, with *sola scriptura* unable to settle it, drove the later divisions.
  Summary only (reviews, a university press release). A reviewer's objection is that
  fragmentation across rival authorities predates the Reformation. Held against it here: the
  table cannot tell authority from the will in conversion on the four traditions where authority
  is commonly stated (`authority_not_separable_from_mono`), so authority is neither confirmed
  nor excluded as the one cause.
- **Several differences, none basic.** The “differentiated consensus” of the Lutheran–Catholic
  dialogue, worked out fully in the *Joint Declaration*, holds that a fundamental agreement can
  carry remaining differences. Summary only (one Springer chapter), and the *Declaration* itself
  was read in part for `Justification/`. Here the unit is not a consensus but the least number of
  independent disagreements.
- **One fundamental difference.** A line in Catholic and Protestant theology holds that the
  confessions differ at root in one place, which unfolds into the particular differences:
  Gisbert Greshake, “Was trennt?” (2006), and Karl-Heinz Menke, *Sakramentalität* (2015), for
  whom the root is the sacramental tie of Christ to the Church. Neither was read; Menke is quoted
  here from a review by Leonardo De Chirico (Evangelical Focus, read in full), who agrees. On our
  table no one yes-or-no premise expresses all the disagreements, since two do not suffice even
  in combination (`Roots.lean`). That does not refute the thesis, which is about a way of
  thinking and not a premise that sorts atoms, but it bounds how it can be cashed out.
- **Differences of language.** Porada, *Religions* (2026), abstract: part of the division is that
  the same words carry different histories. Legrand, *The Ecumenical Review* (2019), and Chapman,
  *Ecclesiology* (2012), abstracts: on what “differentiated consensus” achieves and leaves
  unclear. Here every identification of one tradition's term with another's is a named premise.
- **Formal work on the doctrines.** The searches found formal treatments of the Trinity, of
  Christology and of Gödel's ontological argument in Isabelle, Coq and Lean (summaries), and two
  items of 2026 seen in abstract only: Sinan Ibaguner, “Catholic vs Orthodox Christianity: A
  Symbolic Logic Analysis” (PhilPapers), with axioms for each side and the contradictions between
  them, and V. W. Couey, “Hekhal Chakirot” (Zenodo), a map of the two-sided questions on which
  disputes turn across the Abrahamic traditions. Neither abstract reports a proved lower bound
  on the number of premises. That is not proof that no earlier one exists.

## Already known

That the Reformed, Lutheran and Wesleyan positions line up in a rough order on the will, loss and
sacraments, and that Orthodox and Catholic agree against all of them on faith alone, is familiar
from general knowledge of the history of doctrine, not checked here against a source. What is added
is that the order is checked on named texts, that the count has a proved lower bound, and that
each cell of the order is read from a document.

## Texts

All the primary texts are those listed in the `literature.md` of each doctrine. Added for this
page: *Augsburg Confession* XI, XII, XVIII, *Epitome* III.6, IV.19 and XI, and *Solid
Declaration* XI, in full, in the English of bookofconcord.org (translation not named); these
settle the Lutheran cells on loss of grace (Augsburg XII.7, Epitome IV.19), certainty (Epitome XI.12,
III.6) and election (Solid Declaration XI.87–88, 81).

## Texts that fill cells outside justification

| Text | Read | Edition | What it settles |
|---|---|---|---|
| Methodist *Articles of Religion* (Wesley's revision of the Thirty-nine) | full | English, [Wikisource](https://en.wikisource.org/wiki/Articles_of_Religion_(Methodist)) | V: scripture suffices. XII: grace can be departed from. XVI, XVIII: sacraments are "certain signs of grace"; the body is given "only after a heavenly and spiritual manner", received by faith; transubstantiation repugnant to scripture |
| Council of Trent, session 4, decree on the scriptures | part (the decree on books and traditions) | Latin, [Wikisource](https://la.wikisource.org/wiki/Concilium_Tridentinum) | truth and discipline are in written books "et sine scripto traditionibus", received with equal reverence |
| Westminster Confession I | part (§§6–10) | English, [OPC](https://opc.org/wcf.html) | nothing is to be added to scripture, by revelation or tradition |
| Formula of Concord, Epitome, Summary, Rule and Norm | full (that part) | English, [bookofconcord.org](https://bookofconcord.org/epitome/) | scripture is "the sole rule and standard" |
| Confession of Dositheus, decrees 1–3 and 15–17 | part | English, [catholicity.elcore.net](https://www.catholicity.elcore.net/ConfessionOfDositheus.html); the Greek not read | 2: the Church's witness is not inferior to scripture's. 15: sacraments are not bare signs and of necessity give grace. 17: the reserved bread is the body before, in and after use |
| Wesley, *A Treatise on Baptism* (in Holden's 1871 reprint) | part (I–III and the start of IV) | English, [wesleyscholar.com](https://wesleyscholar.com/wp-content/uploads/2018/11/Tracts-on-Baptism-Godparents-1756-1752-reprint.pdf) | baptism washes away original sin and is necessary "in the ordinary way". Not used: the Articles (XVII) call it only "a sign of regeneration", and the Wesleyan baptism cells are left open until Wesley's sermons on the new birth are read |

**The Baptist cells.** Second London Baptist Confession (1689), English,
[Wikisource](https://en.wikisource.org/wiki/1689_Baptist_Confession_of_Faith); read in part, the sections that bear on the table: 1.1, 1.10, 2.3, 3.5,
9.3, 10.2, 11.1–2, 16.5, 17.1–2, 18.2–3, 29 and 30. It follows Westminster closely, which is
why the two agree; where it departs, in chapter 29, the table differs.

## Not obtained

Gregory's book, Harding Meyer's account of differentiated consensus, Wesley's *Minutes*,
Palamas. Calvin, Dort and the Heidelberg Catechism are not yet read for this page. Orthodox and Wesleyan positions on the Trinity, and the Lutheran and Reformed
ones, are not in the Trinity bundles.
