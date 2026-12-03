<script>
	import Scene from './Scene.svelte';
	import { calls } from './renderer3.js';
	calls.length = 0;
	export { calls };
</script>
<Scene />
<p>after</p>
