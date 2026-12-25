<script>
	let { x, tag, rest, Child } = $props();
	function f() {}
</script>

<div role="checkbox" aria-checked={x}>x</div>
<div role="checkbox" {...rest}>x</div>
<div role="combobox" aria-controls={x} aria-expanded={x}>x</div>
<div role="combobox" {...rest}>x</div>
<div role="heading" aria-level={x}>x</div>
<div role="heading" {...rest}>x</div>
<div role="menuitemcheckbox" aria-checked={x}>x</div>
<div role="menuitemcheckbox" {...rest}>x</div>
<div role="menuitemradio" aria-checked={x}>x</div>
<div role="menuitemradio" {...rest}>x</div>
<div role="meter" aria-valuenow={x}>x</div>
<div role="meter" {...rest}>x</div>
<div role="option" aria-selected={x}>x</div>
<div role="option" {...rest}>x</div>
<div role="radio" aria-checked={x}>x</div>
<div role="radio" {...rest}>x</div>
<div role="scrollbar" aria-controls={x} aria-valuenow={x}>x</div>
<div role="scrollbar" {...rest}>x</div>
<div role="slider" aria-valuenow={x}>x</div>
<div role="slider" {...rest}>x</div>
<div role="switch" aria-checked={x}>x</div>
<div role="switch" {...rest}>x</div>
<div role="treeitem" aria-selected={x}>x</div>
<div role="treeitem" {...rest}>x</div>
<div role="command composite input landmark range roletype section sectionhead select structure widget window alertdialog button cell columnheader dialog doc-backlink doc-biblioref doc-glossref doc-noteref grid gridcell link listbox menu menubar menuitem radiogroup row rowheader searchbox spinbutton tab tablist tabpanel textbox toolbar tree treegrid alert application article banner blockquote caption code complementary contentinfo definition deletion directory doc-abstract doc-acknowledgments doc-afterword doc-appendix doc-biblioentry doc-bibliography doc-chapter doc-colophon doc-conclusion doc-cover doc-credit doc-credits doc-dedication doc-endnote doc-endnotes doc-epigraph doc-epilogue doc-errata doc-example doc-footnote doc-foreword doc-glossary doc-index doc-introduction doc-notice doc-pagebreak doc-pagefooter doc-pageheader doc-pagelist doc-part doc-preface doc-prologue doc-pullquote doc-qna doc-subtitle doc-tip doc-toc document emphasis feed figure form graphics-document graphics-object graphics-symbol group img insertion list listitem log main mark marquee math navigation none note paragraph presentation progressbar region rowgroup search separator status strong subscript superscript table term time timer tooltip generic">x</div>
<div role="switch" aria-checked>x</div>
<div role="switch checkbox" aria-checked={x}>x</div>
<svelte:element this={tag} role="heading">x</svelte:element>
