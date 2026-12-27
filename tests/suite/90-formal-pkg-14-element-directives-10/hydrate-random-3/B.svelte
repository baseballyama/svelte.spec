<svelte:options runes />
<script>
	let { n, c, u, f, fns } = $props();
</script>

<svelte:element this={u} {@attach n % 2 ? fns.d25 : f} use:fns.d26 data-n={n}>texttext<b {@attach c && fns.d28} {@attach c && fns.d29} data-n={n}></b></svelte:element>
