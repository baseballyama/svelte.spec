<script>
	let { t, children } = $props();
</script>

<svelte:element this={t}></svelte:element>
{@render children()}
<svg>
	<svelte:element this={t}></svelte:element>
	{@render children()}
</svg>
