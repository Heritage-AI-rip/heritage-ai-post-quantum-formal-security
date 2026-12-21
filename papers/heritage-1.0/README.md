# Building the paper

## English edition

The checked-in [English PDF](pdf/heritage-1.0-en.pdf) was produced with pdfLaTeX and BibTeX. The figures are drawn in TikZ. On Ubuntu, the build uses `latexmk`, `lmodern`, `texlive-latex-recommended`, `texlive-latex-extra`, `texlive-pictures`, `texlive-plain-generic` and `texlive-bibtex-extra`.

From this directory, fetch the two upstream dependencies from the [IACR LaTeX project](https://github.com/IACR/latex/tree/ff74ec4b3bddcfd9f7acaad62ead3f39520fe187) (LPPL 1.3c). Check the file digests before compiling. Run these commands in Bash.

```bash
set -e
mkdir -p build
base=https://raw.githubusercontent.com/IACR/latex/ff74ec4b3bddcfd9f7acaad62ead3f39520fe187
curl -fsSL "$base/iacrj/iacrj.cls" -o build/iacrj.cls
curl -fsSL "$base/metacapture/metacapture.sty" -o build/metacapture.sty
sha256sum -c <<'DIGESTS'
541d71f0d08a14540532585c9d26da319113472a41dca3164d9d3bb2bf470663  build/iacrj.cls
e12378a3fddc2be767338e384dd90d03065736479c18cd2c5d1e0e0a7c6d66fb  build/metacapture.sty
DIGESTS
TEXINPUTS=".:$PWD/build:" latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build heritage-1.0-zenodo.tex
```

The output is `build/heritage-1.0-zenodo.pdf`. Different TeX distributions, fonts and creation timestamps can change PDF digests. The repository PDFs include document properties for each language. The title, author, subject and keywords are stored in the PDF metadata. The English PDF has the same pages and links as the [Zenodo original](https://doi.org/10.5281/zenodo.25481404). Adding metadata changes its SHA-256 digest.

| English PDF | SHA-256 |
| --- | --- |
| Zenodo, version 1 | `7a7858e05dbab409db75999dbb950fe3396e0fea3a91bf84c35813c852251d60` |
| [Repository copy](pdf/heritage-1.0-en.pdf) | `6739b91fc84d3e77c5489cf87e99a4cd83d7f887b850580b70095064ef9cbdc7` |

## Translations

The ten translations use LuaLaTeX, BibTeX, the `alphaurl` bibliography style, the article class and the fonts specified in [heritage-translation.sty](translations/heritage-translation.sty). The language codes are `ar`, `de`, `es`, `fr`, `it`, `ja`, `ko`, `pt`, `ru` and `zh`. Each edition uses the same [bibliography](references.bib) and [Lean reference macros](macros.tex) as the English original.

On Ubuntu 24.04, add the following packages to those listed for the English build.

```text
texlive-luatex fonts-noto-core fonts-noto-mono fonts-noto-cjk
texlive-lang-arabic texlive-lang-cyrillic texlive-lang-french
texlive-lang-german texlive-lang-italian texlive-lang-portuguese texlive-lang-spanish
```

From this directory, choose a language and run the commands below in Bash. For example, `it` produces `build/translations/heritage-1.0-it.pdf`. Each language has its own `content.tex`, so the working directory comes first in the search path.

```bash
set -e
paper="$PWD"
lang=it
mkdir -p "$paper/build/translations"
(
  cd "translations/$lang"
  export TEXINPUTS=".:$paper/translations:$paper:$paper/build:"
  export BIBINPUTS="$paper:"
  latexmk -lualatex -interaction=nonstopmode -halt-on-error -outdir="$paper/build/translations" "heritage-1.0-$lang.tex"
)
```

The [edition record](translations/edition.tex) identifies the English original. The English text prevails if a translation differs. The paper and the translations are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
