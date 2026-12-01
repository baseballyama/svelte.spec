<script>
	import Scene from './Scene.svelte';
	let msg = $state('hi');
	export function set(v) { msg = v; }
</script>
<div><Scene {msg} /></div>
<Scene msg="top" />
<p>after</p>
