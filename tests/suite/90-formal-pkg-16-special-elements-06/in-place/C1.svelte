<script>
	let { s } = $props();
</script>

<svelte:head>
	{#each [...s.v1] as k (k)}
		{#if s.v0}
			<meta name="n" />
		{:else}
			<meta name="o" />
			<meta name="o2" />
		{/if}
	{/each}
</svelte:head>
