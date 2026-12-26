<script>
	import C0 from './C0.svelte';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
</script>

<div><p></p><C0 /></div>
<C1><p><C2 /></p><C3 /></C1>
<C4 />
<section><div><p class="a"><i></i></p></div></section>
<C5><div><p></p></div></C5>

<style>
	p:is(:global(.a) p) { border-top-style: dotted; z-index: 1; }
	p:is(:global(div > p, .a)) { border-right-style: dotted; z-index: 2; }
	p:where(section :global(.a)) { border-bottom-style: dotted; z-index: 3; }
	p:has(> :global(i)) { border-left-style: dotted; z-index: 4; }
	p:has(> :global(i.a, b)) { float: left; z-index: 5; }
	p:not(:global(.a) p) { clear: both; z-index: 6; }
	p:not(:global(.a, .b)) { position: relative; z-index: 7; }
	div:has(:global(p.a) > i) { table-layout: fixed; z-index: 8; }
	:global(p):not(section p) { vertical-align: top; z-index: 9; }
</style>
