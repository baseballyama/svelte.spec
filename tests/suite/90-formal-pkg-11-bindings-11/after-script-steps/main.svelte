<script>
	import { acts, log } from './state.js';
	import Scene0 from './Scene0.svelte';
	import Scene1 from './Scene1.svelte';
	import Scene2 from './Scene2.svelte';
	import Scene3 from './Scene3.svelte';
	import Scene4 from './Scene4.svelte';

	const scenes = [Scene0, Scene1, Scene2, Scene3, Scene4];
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
