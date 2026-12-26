<script>
	import C0 from './C0.svelte';
	import C1 from './C1.svelte';
</script>

<div class="x"><p class="a"><b></b></p><C0 />{@html "<b></b>"}</div>
<p><b></b></p>
<C1 />

<style>
	p { z-index: 1; }
	.x p, .u { z-index: 2; }
	@media (min-width: 1px) {
		p { z-index: 3; }
		.x p, .u { z-index: 4; }
		.u { z-index: 5; }
		div > p b { z-index: 6; }
		:global(p) b { z-index: 7; }
	}
	@supports (display: grid) {
		p { z-index: 8; }
		@media print {
			.a b { z-index: 9; }
			i { z-index: 10; }
		}
	}
	@layer one {
		p { z-index: 11; }
		@layer two { b { z-index: 12; } }
	}
	@layer { b { z-index: 13; } }
	@container (min-width: 1px) {
		p { z-index: 14; }
		.u { z-index: 15; }
	}
	@container side (min-width: 2px) {
		.x > p { z-index: 16; > b { z-index: 17; } }
	}
</style>
