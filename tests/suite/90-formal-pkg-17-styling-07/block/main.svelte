<script>
	import C0 from './C0.svelte';
</script>

<p class="a"><b></b></p>
<C0 />
{@html "<div><p><b></b></p></div>"}
<div><p class="a c"></p></div>

<style>
	:global {
		p { border-top-style: dotted; z-index: 1; }
		div p { border-right-style: dotted; z-index: 2; }
		.a {
			&.c { border-bottom-style: dotted; z-index: 3; }
			b { border-left-style: dotted; z-index: 4; }
			> b { float: left; z-index: 5; }
			div & { clear: both; z-index: 6; }
		}
		@media all {
			b { position: relative; z-index: 7; }
		}
		p:not(.c):has(b) { table-layout: fixed; z-index: 8; }
	}
</style>
