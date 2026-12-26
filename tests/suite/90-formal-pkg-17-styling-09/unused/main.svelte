<script>
	import C0 from './C0.svelte';
	import C1 from './C1.svelte';
</script>

<div class="x"><p class="a"><b></b></p><C0 />{@html "<b></b>"}</div>
<p><b></b></p>
<C1 />

<style>
	.u { z-index: 1; }
	.u, p { z-index: 2; }
	p, p.u, .x { z-index: 3; }
	div.v p { z-index: 4; }
	p.u { b { z-index: 5; } }
	p {
		z-index: 6;
		&.u { z-index: 7; }
		.u &, & b { z-index: 8; }
		.v { z-index: 9; }
	}
	p:is(.a, .u) { z-index: 10; }
	p:where(.v, .a) b { z-index: 11; }
	p:not(.a).v { z-index: 12; }
	:global(.v) b { z-index: 13; }
	.u :global(b) { z-index: 14; }
	p[title] { z-index: 15; }
	b[data-n='1'], .x[title], b { z-index: 16; }
	p:is([title], .a, [data-n]) b { z-index: 17; }
	:global([title]) b { z-index: 18; }
	@media all { .u { z-index: 19; } }
</style>
