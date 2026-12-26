<script>
	import C0 from './C0.svelte';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
</script>

<div><p></p><C0 />{@html "<p class='b'><i></i></p>"}</div>
<C1><p></p><section><C2 /></section></C1>
<C3 />

<style>
	:global(p) { border-top-style: dotted; z-index: 1; }
	div :global(p) { border-right-style: dotted; z-index: 2; }
	div > :global(p) { border-bottom-style: dotted; z-index: 3; }
	:global(.a) p { border-left-style: dotted; z-index: 4; }
	:global(.a) > :global(p) { float: left; z-index: 5; }
	:global(.a p) { clear: both; z-index: 6; }
	div :global(p i) { position: relative; z-index: 7; }
	:global(body) p { table-layout: fixed; z-index: 8; }
	section :global(p):not(.a) { vertical-align: top; z-index: 9; }
	:global(p):not(.a):not(.b) { margin-top: 3px; z-index: 10; }
</style>
