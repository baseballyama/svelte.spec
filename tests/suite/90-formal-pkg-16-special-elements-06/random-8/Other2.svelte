<script>
	import C11 from './C11.svelte';
	let { s } = $props();
</script>

{#if s.v0}
	<div title="n94">
		<p title="n95"></p>
	</div>
{/if}
<svelte:head>
	<title>n103 {s.v5}</title>
	<C11 {s} />
</svelte:head>
{#each [...s.v2] as k (k)}
	{#each [...s.v3] as k (k)}
		<p title="n96"></p>
		<p title="n97"></p>
	{/each}
{/each}
