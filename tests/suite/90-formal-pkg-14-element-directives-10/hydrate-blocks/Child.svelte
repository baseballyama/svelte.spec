<svelte:options runes />
<script>
	let { n, c, fns, children } = $props();
</script>

<section {@attach fns.l}>{@render children()}{#if c}<b use:fns.m>{n}</b>{/if}</section><i use:fns.o></i>
