<script>
	let { t, n, children } = $props();
</script>

<svelte:element this={t}></svelte:element>
<svg>
	{@render children()}
	<svelte:element this={t} xmlns={n}></svelte:element>
</svg>
{@render children()}
