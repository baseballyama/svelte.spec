<script>
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	let { s } = $props();
</script>

{#each [...s.v2] as k (k)}
	{#each [...s.v3] as k (k)}
		<p title="n0"></p>
	{/each}
	<div title="n1">
		<p title="n2"></p>
		<p title="n3"></p>
	</div>
{/each}
<svelte:head>
	<title>n19 {'l'}</title>
	{#if s.v0}
		<C2 {s} />
		{#if s.v0}
			<meta name="n13" />
			<meta name="n14" />
		{/if}
		<title>n17 {s.v5}</title>
	{/if}
	{#each [...s.v2] as k (k)}
		<C3 {s} {k} />
		<title>n18 {k}</title>
	{/each}
</svelte:head>
{#each [...s.v3] as k (k)}
	{#if s.v0}
		<p title="n4"></p>
	{/if}
	<C4 {s} {k} />
{/each}
