<script>
	import C0 from './C0.svelte';
	import C1 from './C1.svelte';
</script>

<div class="x"><p class="a"><b></b></p><C0 />{@html "<b></b>"}</div>
<p><b></b></p>
<C1 />

<style>
	.u, p { z-index: 1; }
	p, .u { z-index: 2; }
	.u, .v, p, i, u, b, .w { z-index: 3; }
	p, .u > b, b { z-index: 4; }
	.u,p,.v,b{z-index: 5;}
	.u[title="a, b */ { }"], p { z-index: 6; }
	p /* one, two */, /* three */ .u /* , four */, b { z-index: 7; }
	.u /* } */ { z-index: 8; }
	.u { z-index: 9; p { z-index: 10; } @media all { z-index: 11; } }
	p { z-index: 12; }
	p:is(.u, .a, .v) { z-index: 13; }
	p:is(.a, .u):where(.v, .a) b { z-index: 14; }
	div:has(.u, p) { z-index: 15; }
	:is(.u, .v) p { z-index: 16; }
	.x { .u, p { z-index: 17; } .v { z-index: 18; } b { z-index: 19; } }
	@media all { .u { z-index: 20; } }
	b { z-index: 21; }
</style>
