<script>
	let { s } = $props();
</script>

{#if s.v1}
	<p title="n0"></p>
	<p title="n1"></p>
{:else}
	<p title="n2"></p>
	<p title="n3"></p>
{/if}
<svelte:head>
	{#each [...s.v2] as k (k)}
		<meta name="n4" />
		<title>n6 {k}</title>
	{/each}
	<meta name="n5" />
	<title>n7 {s.v7}</title>
</svelte:head>
