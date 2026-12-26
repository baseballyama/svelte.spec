<script>
	let { s } = $props();
</script>

<svelte:head>
	{#each [...s.v2] as k (k)}
		{#if s.v1}
			<meta name="n41" />
			<meta name="n42" />
		{:else}
			<meta name="n43" />
			<meta name="n44" />
		{/if}
	{/each}
	<title>n45 {null}</title>
</svelte:head>
{#if s.v0}
	{#if s.v1}
		<p title="n37"></p>
		<p title="n38"></p>
	{/if}
	{#each [...s.v3] as k (k)}
		<p title="n39"></p>
	{/each}
{:else}
	{#if s.v1}
		<p title="n40"></p>
	{/if}
{/if}
