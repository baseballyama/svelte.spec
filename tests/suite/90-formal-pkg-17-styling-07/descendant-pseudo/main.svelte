<script>
	import C0 from './C0.svelte';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
</script>

<div><p></p><C0 /></div>
<C1><p></p></C1>
<div><b></b></div>
<q><C2 /></q>

<style>
	div { p { border-top-style: dotted; z-index: 1; } > p { border-right-style: dotted; z-index: 2; } }
	p:is(div p) { border-bottom-style: dotted; z-index: 3; }
	:where(div > p) { border-left-style: dotted; z-index: 4; }
	div:has(b) { float: left; z-index: 5; }
	p:not(div p) { clear: both; z-index: 6; }
	:is(div) :is(p) { position: relative; z-index: 7; }
</style>
