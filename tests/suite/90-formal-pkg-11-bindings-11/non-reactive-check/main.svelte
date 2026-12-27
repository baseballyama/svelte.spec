<script>
	import { acts, log } from './state.js';
	import Scene0 from './Scene0.svelte';
	import Scene1 from './Scene1.svelte';
	import Scene2 from './Scene2.svelte';
	import Scene3 from './Scene3.svelte';
	import Scene4 from './Scene4.svelte';
	import Scene5 from './Scene5.svelte';
	import Scene6 from './Scene6.svelte';
	import Scene7 from './Scene7.svelte';
	import Scene8 from './Scene8.svelte';
	import Scene9 from './Scene9.svelte';
	import Scene10 from './Scene10.svelte';
	import Scene11 from './Scene11.svelte';
	import Scene12 from './Scene12.svelte';
	import Scene13 from './Scene13.svelte';
	import Scene14 from './Scene14.svelte';
	import Scene15 from './Scene15.svelte';
	import Scene16 from './Scene16.svelte';
	import Scene17 from './Scene17.svelte';
	import Scene18 from './Scene18.svelte';
	import Scene19 from './Scene19.svelte';
	import Scene20 from './Scene20.svelte';
	import Scene21 from './Scene21.svelte';

	const scenes = [Scene0, Scene1, Scene2, Scene3, Scene4, Scene5, Scene6, Scene7, Scene8, Scene9, Scene10, Scene11, Scene12, Scene13, Scene14, Scene15, Scene16, Scene17, Scene18, Scene19, Scene20, Scene21];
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
