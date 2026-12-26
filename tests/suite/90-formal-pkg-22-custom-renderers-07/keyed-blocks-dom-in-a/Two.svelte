<svelte:options customRenderer="./a.js" />
<script>
	let { s } = $props();
</script>
<two>{s}</two>
