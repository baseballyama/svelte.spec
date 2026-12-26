<svelte:options customRenderer="./z.js" />
<script>
	let { s, t, b, c, l, e, f, children } = $props();
</script>
{s}{@render children()}{s}
