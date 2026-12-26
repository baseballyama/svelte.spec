<script>
	import C0 from './C0.svelte';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
</script>

<div><p></p><C0 /></div>
<C1 />
<div class="a"><C2 /></div>
<C3><p><i></i></p></C3>

<style>
	div :global p { border-top-style: dotted; z-index: 1; }
	div :global .a i { border-right-style: dotted; z-index: 2; }
	div :global q > p { border-bottom-style: dotted; z-index: 3; }
	div :global.a { border-left-style: dotted; z-index: 4; }
	div :global.a q > p { float: left; z-index: 5; }
	div :global p:not(.a) { clear: both; z-index: 6; }
	p :global i { position: relative; z-index: 7; }
	p :global:has(i) { table-layout: fixed; z-index: 8; }
</style>
