<script>
	import C0 from './C0.svelte';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
</script>

<p></p>
<C0 />
<C1 />
<div><q></q><C2 /></div>
<q><C3 /></q>
<C4><q></q></C4>

<style>
	:global(p, .a) { border-top-style: dotted; z-index: 1; }
	:global(p.a, div .a, div > q) { border-right-style: dotted; z-index: 2; }
	div { :global(q, i) { border-bottom-style: dotted; z-index: 3; } }
	div { > :global(.b, q.a) { border-left-style: dotted; z-index: 4; } }
	q:has(:global(b i, u)) { float: left; z-index: 5; }
	q:is(:global(div q, u)) { clear: both; z-index: 6; }
</style>
