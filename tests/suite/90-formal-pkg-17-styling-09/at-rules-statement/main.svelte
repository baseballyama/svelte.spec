<script>
	import C0 from './C0.svelte';
	import C1 from './C1.svelte';
</script>

<div class="x"><p class="a"><b></b></p><C0 />{@html "<b></b>"}</div>
<p><b></b></p>
<C1 />

<style>
	p { @apply --x; z-index: 1; }
	p { @apply --x, .y !important; z-index: 2; b { @apply --y; z-index: 3; } }
	@unknown foo, bar;
	.x p, .u { @tailwind base; z-index: 4; @apply --z; > b { z-index: 5; } }
	@unknown (a) { p { z-index: 6; } .u { z-index: 7; } }
	p { z-index: 8; @unknown; }
	:global { @apply --x; b { @apply --x; z-index: 9; } }
</style>
