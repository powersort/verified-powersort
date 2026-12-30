# The page

<https://powersort.github.io/verified-powersort/> is one HTML file, put together from the parts in this folder. So is the [animation for lectures](https://powersort.github.io/verified-powersort/lecture.html) that belongs to it.

    python3 page/build.py                       # -> dist/index.html and dist/lecture.html
    npm install --no-save playwright && npx playwright install && node page/test.js      # the test in three browsers

| | |
|---|---|
| `src/page.html`, `page.css`, `base.css` | the text and its looks |
| `src/model.js` | the merge tree of a list of run lengths, step by step |
| `src/stage.js` | how things are drawn: levels, poles, rods, slabs, boxes, and how they move |
| `src/pictures.js` | the pictures |
| `src/lean.js`, `lean.css` | the Lean panels: hover cards, links, and the values for the example |
| `generated/` | the Lean code with all information about it, made by `leanweb/extract.sh` |
| `src/lecture.html`, `lecture.css`, `lecture.js` | the animation for lectures: piles and sieves, one step at a time |

Another address for the page or the repository is set at the top of `build.py`.

## The Lean panels

Nobody types the Lean code into the page. It comes from the files of the project, with Lean's own information about every name and every step of a proof. This is exported by [SubVerso](https://github.com/leanprover/subverso), the library behind Verso.

1. `leanweb/extract.sh` exports all files of the project and calls `leanweb/tools/gen.py`.
2. `gen.py` makes one panel per part of the page and one card per definition or theorem. The table `GROUPS` at its top says what goes where. It fails if something is missing. The text of a card is the comment above the definition or theorem in the Lean file.
3. `python3 test/up_to_date.py` finds out whether the panels are up to date.

The values "with the example runs" are computed in the browser by functions in `src/lean.js` that mirror the definitions in Lean. To compare them with Lean, on 69 lists of run lengths:

    cd page/leanweb
    lake env lean --run check/Vals.lean > check/lean.out
    node check/js.js && diff check/lean.out check/js.out
