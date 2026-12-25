<svelte:options customRenderer="./b.js" />
<script>
	let { p, children } = $props();
</script>
<in-A a={p}>{@render children?.()}</in-A>{p}
<style>in-A { x: y }</style>
