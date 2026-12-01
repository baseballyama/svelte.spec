<script>
	import Scene from './Scene.svelte';
	import { reset } from './renderer.js';
	export const rstate = reset();
	let n = $state(1);
	export function inc() { n++; }
</script>
{#snippet label(x)}<em>dom {x} {n}</em>{/snippet}
<Scene {label}><p>children {n}</p></Scene>
<hr />
