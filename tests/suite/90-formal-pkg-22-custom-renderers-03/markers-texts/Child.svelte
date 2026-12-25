<svelte:options customRenderer="./renderer.js" />
<script>
	let { children, p = 'z' } = $props();
</script>
{p}{@render children()}{p}
