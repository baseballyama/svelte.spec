<script>
	let { tag, s, c } = $props();
</script>

[<svelte:element this={tag} id="i" title={s} hidden={c} class={s}>{s}{#if c}<b>{s}</b>{/if}.</svelte:element>]
