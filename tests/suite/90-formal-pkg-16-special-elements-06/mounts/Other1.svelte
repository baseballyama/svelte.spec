<script>
	let { s } = $props();
</script>

<svelte:head>
	{#if s.v0}
		<meta name="b1" />
	{:else}
		<meta name="b2" />
		<meta name="b3" />
	{/if}
	<title>second</title>
</svelte:head>
<p title="tb"></p>
