<svelte:options customRenderer="./renderer.js" />
<script>
	let { children } = $props();
</script>
{@render children?.()}
