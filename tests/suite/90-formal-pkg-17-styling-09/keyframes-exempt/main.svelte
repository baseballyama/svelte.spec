<script>
	import C0 from './C0.svelte';
</script>

<C0 />

<style>
	@keyframes k { from { top: 1px; left: 2px; } 25%, 75.5% { top: 3px; } to { top: 4px; } }
	@keyframes j { 0% { top: 5px; } 100% { top: 6px; } }
	@media all { @keyframes i { from { top: 7px; } } }
	@layer one { @supports (display: grid) { @keyframes h { to { top: 8px; } } } }
	p { z-index: 1; animation: 1s k; }
	@keyframes -global-g { from { top: 9px; } }
</style>
