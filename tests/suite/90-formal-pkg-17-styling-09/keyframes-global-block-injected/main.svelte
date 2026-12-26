<script>
	import C0 from './C0.svelte';
	import C1 from './C1.svelte';
</script>

<div class="x"><p class="a"><b></b></p><C0 />{@html "<b></b>"}</div>
<p><b></b></p>
<C1 />

<style>
	:global {
		@keyframes g { from { top: 1px; } }
		@keyframes both { from { top: 2px; } }
		@keyframes -global-one { from { top: 3px; } }
		@media all { @keyframes deep { from { top: 4px; } } }
		b { z-index: 1; animation-name: g, both, one, deep; }
	}
	@keyframes both { from { top: 5px; } }
	@keyframes -global-two { from { top: 6px; } }
	p { z-index: 2; animation-name: g, both, one, two, deep; }
	p { z-index: 3; animation: g 1s, 2s both; }
</style>
