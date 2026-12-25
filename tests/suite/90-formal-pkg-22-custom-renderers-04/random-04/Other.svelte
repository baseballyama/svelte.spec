<svelte:options customRenderer="./b.js" />
<script>
	let { p, children } = $props();
</script>
<in-A class={p} class:m={p}>{@render children?.()}</in-A><leaf></leaf>
<style>.m { y: z } leaf { x: 2 }</style>
