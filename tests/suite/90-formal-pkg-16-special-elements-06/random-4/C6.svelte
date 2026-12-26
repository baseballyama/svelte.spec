<script>
	let { s } = $props();
</script>

<svelte:head>
	{#key s.v4}
		<meta name="n40" />
		<meta name="n41" />
		<title>n42 {s.v5}</title>
	{/key}
</svelte:head>
{#if s.v1}
	<meta name="n37" />
{:else}
	<meta name="n38" />
	<meta name="n39" />
{/if}
