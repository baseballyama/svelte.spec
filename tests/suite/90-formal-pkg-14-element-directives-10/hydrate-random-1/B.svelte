<svelte:options runes />
<script>
	let { n, c, t, fns } = $props();
</script>

<svelte:element this={t} class:on={c}><b data-n={n}></b>text<b use:fns.d55 {@attach fns.d56} style:color={c ? "red" : null}></b></svelte:element>
