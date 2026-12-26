<svelte:options customRenderer="./a.js" />
<script>
	let { p, q, children } = $props();
</script>
<in-A onclick={p} {...q}></in-A>{@render children?.()}
