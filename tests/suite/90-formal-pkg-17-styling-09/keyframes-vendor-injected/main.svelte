<script>
	import C0 from './C0.svelte';
	import C1 from './C1.svelte';
</script>

<div class="x"><p class="a"><b></b></p><C0 />{@html "<b></b>"}</div>
<p><b></b></p>
<C1 />

<style>
	@-webkit-keyframes w { from { top: 1px; } 50%, to { top: 2px; } }
	@-moz-keyframes m { from { top: 1px; } }
	@-o-keyframes o { from { top: 1px; } }
	@-ms-keyframes s { from { top: 1px; } }
	@-webkit-keyframes k { from { top: 3px; } }
	@keyframes k { from { top: 3px; } }
	:global { @-webkit-keyframes g { from { top: 4px; } } }
	@-webkit-keyframes -global-h { from { top: 5px; } }
	p { z-index: 1; animation-name: w, m, o, s, k, g, h; }
</style>
