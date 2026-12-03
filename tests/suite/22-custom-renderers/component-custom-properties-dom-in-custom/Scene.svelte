<svelte:options customRenderer="./renderer.js" />
<script>
	import Dom from './Dom.svelte';
	let color = $state('red');
	export function set(v) { color = v; }
</script>
<box><Dom --color={color} /></box>
