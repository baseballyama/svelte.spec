<svelte:options runes />
<script>
	const p = $props();
</script>

<div {...p}>{@render p.children()}</div><svelte:element this={"i"} {...p}></svelte:element>
