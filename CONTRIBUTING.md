# Contributing

**A mistake, or something that is hard to understand:** please open an issue. This holds for the page as well as for the proof. The most valuable reports are about definitions in [Statements.lean](Statements.lean) that do not say what they should, because Lean cannot find these.

**Code:** this repository is a copy of the main branch of the repository in which we work. So pull requests are not merged here. We take them over there, and they come back with the next update, with your name.

**The proof.** The text above every definition and theorem is shown on the page, right next to the pictures. So it is written for readers who have never seen Lean, and it uses the words of the pictures: level, pole, rod, slab, box, column (see [docs/proof.md](docs/proof.md)). If you change something in the Lean files, make the Lean panels of the page again with `page/leanweb/extract.sh`. If you change a definition or one of the main theorems, change [Statements.lean](Statements.lean) as well.

**The page:** see [page/README.md](page/README.md).

**Before you send something:** `lake build`, `lake build CrossCheck`, `lake comparator` (on Linux) and `python3 test/up_to_date.py`.
