<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
	const ui = { Card: A, group: { list: { Item: B } }, item: C };
</script>

{#each [{ Card: C }, { Card: B }] as ui}<ui.Card />{/each}{#snippet s(ui)}<ui.x.Card />{/snippet}{@render s({ x: { Card: B } })}{#if true}{@const ui = { Card: C }}<ui.Card />{/if}<ui.Card />
