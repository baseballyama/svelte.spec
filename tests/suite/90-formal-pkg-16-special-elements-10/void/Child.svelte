<script>
	let { tag, s } = $props();
</script>

<svelte:element this={tag} title={s} data-n="n">text {s}<i>x</i></svelte:element>
