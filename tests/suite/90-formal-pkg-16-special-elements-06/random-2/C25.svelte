<script>
	let { s } = $props();
</script>

<svelte:head>
	{#each [...s.v3] as k (k)}
		<meta name="n31" />
		<meta name="n32" />
		<title>n33 {k}</title>
	{/each}
</svelte:head>
{#if s.v1}
	<p title="n28"></p>
	<p title="n29"></p>
{/if}
{#key s.v4}
	<p title="n30"></p>
{/key}
