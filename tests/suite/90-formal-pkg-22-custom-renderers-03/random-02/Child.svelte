<svelte:options customRenderer="./renderer.js" />
<script>
	let { p, children } = $props();
</script>
<c-H p={p}>{@render children?.()}</c-H><!--note c-->
