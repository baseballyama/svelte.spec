<script>
	let { extra } = $props();
</script>

<svelte:head>
	<meta name="spec-a" />
	{#if extra}<meta name="spec-a-extra" />{/if}
</svelte:head>
