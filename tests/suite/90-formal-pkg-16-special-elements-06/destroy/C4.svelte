<script>
	let { s, k } = $props();
</script>

<svelte:head>
	<title>item {k}</title>
	<meta name="it" />
	{#if s.v3}
		<meta name="in" />
	{/if}
</svelte:head>
