<script>
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';
	import C11 from './C11.svelte';
	import C15 from './C15.svelte';
	import C16 from './C16.svelte';
	import C18 from './C18.svelte';
	let { s } = $props();
	const D17 = $derived([C15, C16][s.v4]);
</script>

{#key s.v4}
	{#each [...s.v2] as k (k)}
		<p title="n15"></p>
	{/each}
	<div title="n16">
		<p title="n17"></p>
	</div>
{/key}
<svelte:head>
	{#if s.v0}
		<C9 {s} />
		<title>n50 {s.v5} {'l'}</title>
	{:else}
		<C10 {s} />
		{#key s.v4}
			<meta name="n37" />
		{/key}
	{/if}
	<C11 {s} />
	<title>n51 {s.v1 ? s.v6 : s.v7} {s.v0 ? s.v6 : s.v6}</title>
</svelte:head>
{#if s.v0}
	<div title="n18">
		<p title="n19"></p>
		<p title="n20"></p>
	</div>
	<D17 {s} />
{:else}
	<C18 {s} />
{/if}
