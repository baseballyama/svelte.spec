<script>
	import Scene from './Scene.svelte';
	let n = $state(1);
</script>
<button onclick={() => n++}>{n}</button>
<div><Scene {n} /></div>
