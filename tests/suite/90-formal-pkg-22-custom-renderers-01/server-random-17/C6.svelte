<svelte:options customRenderer={null} />
<script>
	let { a = 0, b = "d", children } = $props();
	console.log("s6 " + a);
</script>
{@html "<i>h6</i>"}{@render children?.()}
<style>
	:global(.x) { --mark: c6; }
</style>
