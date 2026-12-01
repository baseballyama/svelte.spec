<script>
	import Scene from './Scene.svelte';
	import { reset } from './renderer.js';
	export const rstate = reset();
	let show = $state(true);
	export function hide() { show = false; }
</script>
<div>{#if show}<Scene />{/if}</div>
