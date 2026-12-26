<script>
	import C0 from './C0.svelte';
	import C1 from './C1.svelte';
</script>

<div class="x"><p class="a"><b></b></p><C0 />{@html "<b></b>"}</div>
<p><b></b></p>
<C1 />

<style>
	div {
		z-index: 1;
		@media all {
			p { z-index: 2; }
			> p { z-index: 3; }
			& { z-index: 4; }
			.u & { z-index: 5; }
			@supports (display: grid) { &.x b, i { z-index: 6; } }
		}
		@container (min-width: 1px) { b { z-index: 7; } }
		@layer one { :global(b) { z-index: 8; } }
	}
	.u { @media all { p { z-index: 9; } } }
	@media all {
		:global { p { z-index: 10; } }
		div :global { b { z-index: 11; } }
		:global(p) { z-index: 12; }
	}
	:global {
		@media all { p > b { z-index: 13; } }
	}
	p :global { @supports (display: grid) { b { z-index: 14; } } }
</style>
