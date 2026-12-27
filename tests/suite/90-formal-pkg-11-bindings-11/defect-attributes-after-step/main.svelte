<script>
	import { acts, log } from './state.js';
	import Scene0 from './Scene0.svelte';

	const scenes = [Scene0];
	let index = $state(-1);
	const Scene = $derived(scenes[index]);

	export { acts, log };
	export function show(i) {
		index = i;
	}
</script>

{#if Scene}
	<Scene />
{/if}
