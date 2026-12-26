<svelte:options customRenderer="./b.js" />
<script>
	let { p, q, children } = $props();
</script>
<in-A onclick={p} {...q}></in-A>{@render children?.()}
