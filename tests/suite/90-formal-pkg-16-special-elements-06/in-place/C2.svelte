<script>
	let { s } = $props();
</script>

<svelte:head>
	<meta name="last" />
	{#if s.v0}
		<meta name="end" />
	{/if}
</svelte:head>
