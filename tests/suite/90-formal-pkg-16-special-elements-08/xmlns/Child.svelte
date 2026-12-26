<script>
	let { t, children } = $props();
</script>

<svelte:element this={t} xmlns="http://www.w3.org/2000/svg"></svelte:element>
<p>
	{@render children()}
</p>
<svelte:element this={t}></svelte:element>
