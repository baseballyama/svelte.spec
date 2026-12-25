<svelte:options customRenderer="./a.js" />
<script>
	let { p, children } = $props();
</script>
<in-A a={p}>{@render children?.()}</in-A>{p}
