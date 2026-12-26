<script>
	import C5 from './C5.svelte';
	let { s } = $props();
</script>

{#if s.v1}
	<C5 {s} />
	{#each [...s.v2] as k (k)}
		<p title="n109"></p>
		<p title="n110"></p>
	{/each}
{/if}
<svelte:head>
	{#key s.v4}
		{#if s.v0}
			<meta name="n111" />
		{/if}
		<title>n112 {s.v1 ? s.v5 : s.v6}</title>
	{/key}
</svelte:head>
