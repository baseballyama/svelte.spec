<script>
	let { s } = $props();
</script>

{#key s.v4}
	<p title="n40"></p>
{/key}
<svelte:head>
	<title>n44 {s.v7}</title>
	{#each [...s.v3] as k (k)}
		<meta name="n41" />
		<meta name="n42" />
		<title>n43 {k}</title>
	{/each}
</svelte:head>
