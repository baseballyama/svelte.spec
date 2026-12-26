<script>
	const yes = Date.now() > 0;
</script>

{#snippet s()}<i>x</i><u>x</u>{/snippet}
<div><p>x</p>{@render s()}<b>x</b></div>
<q>{#each [1, 2] as _}<kbd>x</kbd>{#if yes}<s>x</s>{/if}{/each}</q>
<h1 class="probe">x</h1>

<style>
	p:has(+ i) { border-top-style: dotted; }
	u:has(+ b) { border-right-style: dotted; }
	p:has(+ b) { border-bottom-style: dotted; }
	kbd:has(+ kbd) { border-left-style: dotted; }
	s:has(~ s) { float: left; }
	i:has(~ b) { clear: both; }
	i:has(+ b) { position: relative; }
	p:has(+ u) { table-layout: fixed; }
	b:has(~ i) { vertical-align: top; }
	.probe { outline-style: dotted; }
</style>
