<script>
	import Scene from './Scene.svelte';
	import { reset } from './renderer.js';
	export const rstate = reset();
</script>
<div><Scene n={1} /></div>
<Scene n={2} />
<p>after</p>
