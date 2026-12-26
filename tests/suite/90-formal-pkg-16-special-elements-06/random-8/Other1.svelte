<script>
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	import C8 from './C8.svelte';
	let { s } = $props();
	const D4 = $derived([C2, C3][s.v4]);
	const D10 = $derived([C6, C8][s.v4]);
</script>

<svelte:head>
	{#key s.v4}
		{#each [...s.v3] as k (k)}
			<meta name="n82" />
		{/each}
		<C1 {s} />
		<title>n92 {s.v5}</title>
	{/key}
	<title>n93 {s.v0 ? s.v6 : s.v5} {s.v6}</title>
	<D4 {s} />
</svelte:head>
{#if s.v0}
	{#if s.v0}
		<p title="n62"></p>
	{:else}
		<p title="n63"></p>
	{/if}
{:else}
	<div title="n64">
		<p title="n65"></p>
		<p title="n66"></p>
	</div>
	<C5 {s} />
{/if}
<D10 {s} />
