<script>
	import C0 from './C0.svelte';
	import C1 from './C1.svelte';
</script>

<div><p></p><C0 /><section><p><b></b></p></section></div>
<C1><p><b></b></p></C1>
<p></p>

<style>
	div {
		p { border-top-style: dotted; z-index: 1; }
		> p { border-right-style: dotted; z-index: 2; }
		+ p { border-bottom-style: dotted; z-index: 3; }
		section { p { border-left-style: dotted; z-index: 4; } }
		:is(p) b { float: left; z-index: 5; }
		@media all { b, section > p { clear: both; z-index: 6; } }
	}
	:global(div) {
		p { position: relative; z-index: 7; }
		> p { table-layout: fixed; z-index: 8; }
	}
</style>
