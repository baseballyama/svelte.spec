<svelte:options customRenderer="./a.js" />
<script>
	let { p, children } = $props();
</script>
<in-A class={p} class:m={p}>{@render children?.()}</in-A>
