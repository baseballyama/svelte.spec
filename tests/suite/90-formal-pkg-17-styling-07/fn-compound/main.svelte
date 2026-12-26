<script>
	import C0 from './C0.svelte';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
</script>

<p class="a"><b></b></p>
<p><C0 /></p>
<C1 />
<q class="a c"><C2 /></q>
<q class="a b"></q>
{@html "<q class='a c'><i class='b'></i></q>"}

<style>
	p:global(.a) { border-top-style: dotted; z-index: 1; }
	:global(.a).c { border-right-style: dotted; z-index: 2; }
	:global(p).a b { border-bottom-style: dotted; z-index: 3; }
	p:global(.a) :global(b) { border-left-style: dotted; z-index: 4; }
	q:global(.a):global(.c) { float: left; z-index: 5; }
	q:global(.a):not(.b) { clear: both; z-index: 6; }
	q:global(.a .b) { position: relative; z-index: 7; }
	:is(q, p):global(.a) { table-layout: fixed; z-index: 8; }
</style>
