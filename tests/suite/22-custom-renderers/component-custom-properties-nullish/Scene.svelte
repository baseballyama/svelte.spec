<svelte:options customRenderer="./renderer.js" />
<script>
	import Inner from './Inner.svelte';
	let color = $state('red');
	export function set(v) { color = v; }
</script>
<Inner --color={color} --size="2px" />
