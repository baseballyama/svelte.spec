<script>
	import C0 from './C0.svelte';
	import C1 from './C1.svelte';
</script>

<div class="x"><p class="a"><b></b></p><C0 />{@html "<b></b>"}</div>
<p><b></b></p>
<C1 />

<style>
	p { z-index: 1; animation-name: k; }
	@keyframes k { from { top: 1px; } }
	b { z-index: 2; animation: 1s k }
	p { z-index: 3; animation-name: k, other, j,k ,	kk; }
	@media all { p { z-index: 4; animation: 1s j, k 2s linear infinite; } @keyframes j { to { top: 2px; } } }
	p { b { z-index: 5; animation-name:k } }
	:global(b) { z-index: 6; -webkit-animation: k 1s; }
	:global { b { z-index: 7; -webkit-animation-name: j; } }
	p { z-index: 8; ANIMATION-NAME: k; }
	p { z-index: 9; Animation: 3s k ; animation-duration: 4s; }
	p { z-index: 10; animation-name: K, -k, k-k, k1, j; }
	p { z-index: 11; animation: 1s other; }
	p { z-index: 12; animation-name: "other", none; }
	p { z-index: 13; font-family: k; }
</style>
