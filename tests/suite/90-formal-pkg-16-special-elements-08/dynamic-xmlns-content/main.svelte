<script>
	let { t: t_, n: n_ } = $props();
	let t = $state.raw(t_);
	let n = $state.raw(n_);
	export function set(s) {
		({ t, n } = s);
	}
</script>

<svelte:element this={t} xmlns={n}>
	<svelte:element this={t}></svelte:element>
</svelte:element>
<svelte:element this={t}></svelte:element>
<foreignObject>
	<svelte:element this={t} xmlns={n}>
		<svelte:element this={t}></svelte:element>
	</svelte:element>
</foreignObject>
<svelte:element this={t} xmlns="http://www.w3.org/1999/xhtml">
	<svelte:element this={t} xmlns={n}>
		<svelte:element this={t}></svelte:element>
		<svelte:element this={t} xmlns="http://www.w3.org/2000/svg"></svelte:element>
	</svelte:element>
</svelte:element>
