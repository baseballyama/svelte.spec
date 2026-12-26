<script>
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C4 from './C4.svelte';
	let { s } = $props();
	const D3 = $derived([C1, C2][s.v4]);
</script>

{#each [...s.v3] as k (k)}
	{#each [...s.v2] as k (k)}
		<p title="n46"></p>
		<p title="n47"></p>
	{/each}
{/each}
{#key s.v4}
	<D3 {s} />
{/key}
<svelte:head>
	<C4 {s} />
</svelte:head>
