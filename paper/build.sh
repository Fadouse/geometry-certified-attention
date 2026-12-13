#!/bin/sh
# Build from the checked-in vector figures, without a network connection.
set -eu
cd "$(dirname "$0")"
name=geometry_certified_attention
export TZ=UTC SOURCE_DATE_EPOCH=1797033600 FORCE_SOURCE_DATE=1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
ln -s "$PWD/$name.tex" "$PWD/jmlr2e.sty" "$PWD/references.bib" "$PWD/figures" "$work/"
(
    cd "$work"
    typeset_paper() {
        pdflatex -interaction=nonstopmode -halt-on-error -file-line-error "$name.tex" > run.log ||
            { tail -n 35 run.log; exit 1; }
    }
    typeset_paper
    bibtex "$name" > bib.log || { cat bib.log; exit 1; }
    typeset_paper
    typeset_paper
    # Author-year citations can change page breaks once the bibliography resolves.
    for pass in 1 2 3; do
        grep -Eq 'Rerun to get|has changed' "$name.log" || break
        typeset_paper
    done
    if grep -E 'Warning--|^LaTeX Warning:|^Package .* Warning:|^Overfull |^Missing character:' "$name.blg" "$name.log"; then
        exit 1
    fi
    grep 'Output written on' "$name.log"
)
cp "$work/$name.pdf" "$name.pdf"
