<script>
	let { t: t_, n: n_, c: c_ } = $props();
	let t = $state.raw(t_);
	let n = $state.raw(n_);
	let c = $state.raw(c_);
	export function set(s) {
		({ t, n, c } = s);
	}
</script>

<svelte:head>
	<svelte:element this={t}></svelte:element>
	<svelte:element this={t} xmlns="http://www.w3.org/1999/xhtml"></svelte:element>
	<svelte:element this={t} xmlns="http://www.w3.org/2000/svg">
		<svelte:element this={t}></svelte:element>
	</svelte:element>
	<svelte:element this={t} xmlns={n}></svelte:element>
	{#if c}
		<svelte:element this={t} xmlns="other"></svelte:element>
		<svelte:element this={t}></svelte:element>
	{/if}
</svelte:head>
<svelte:element this={t}></svelte:element>
