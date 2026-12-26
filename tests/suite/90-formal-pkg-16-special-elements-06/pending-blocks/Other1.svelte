<script>
	let { s } = $props();
</script>

<svelte:head>
	<title>last {s.v1}</title>
	{#if s.v0}
		<title>on {s.v1}</title>
	{:else}
		<title>off {s.v1}</title>
	{/if}
	{#each [...s.v2] as k (k)}
		<title>item {k}</title>
	{/each}
	<meta name="m" />
</svelte:head>
