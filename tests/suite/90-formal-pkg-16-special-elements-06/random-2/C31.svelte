<script>
	let { s } = $props();
</script>

{#each [...s.v2] as k (k)}
	<p title="n50"></p>
{/each}
<svelte:head>
	<title>n55 {s.v6}</title>
	{#if s.v0}
		<meta name="n51" />
		<title>n53 {s.v6}</title>
	{:else}
		<meta name="n52" />
		<title>n54 {s.v6}</title>
	{/if}
</svelte:head>
