<svelte:options customRenderer="./renderer.js" />
<script>
	import { state as rendererState } from './renderer.js';
	export const rstate = rendererState;
	let count = $state(0);
	export function increment() { count += 1; }
</script>
<counter>{count}</counter>
