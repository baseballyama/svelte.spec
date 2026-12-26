<script>
	import C20 from './C20.svelte';
	let { s } = $props();
</script>

{#if s.v1}
	{#each [...s.v2] as k (k)}
		<p title="n52"></p>
	{/each}
	<C20 {s} />
{:else}
	{#if s.v1}
		<p title="n56"></p>
	{:else}
		<p title="n57"></p>
		<p title="n58"></p>
	{/if}
{/if}
<svelte:head>
	<title>n62 {s.v6} {s.v7}</title>
	{#each [...s.v3] as k (k)}
		<meta name="n61" />
	{/each}
</svelte:head>
{#each [...s.v3] as k (k)}
	{#each [...s.v2] as k (k)}
		<p title="n59"></p>
		<p title="n60"></p>
	{/each}
{/each}
