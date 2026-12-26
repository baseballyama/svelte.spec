<svelte:options customRenderer="./a.js" />
<script>
	import Three from './Three.svelte';
	let { i } = $props();
</script>
{i}<Three {i} />
