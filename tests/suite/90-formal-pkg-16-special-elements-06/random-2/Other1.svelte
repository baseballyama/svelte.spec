<script>
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	let { s } = $props();
</script>

<C1 {s} />
<svelte:head>
	<title>n105 {s.v1 ? s.v7 : s.v7} {s.v7}</title>
	{#if s.v0}
		<C2 {s} />
		<title>n103 {null} {s.v6}</title>
	{:else}
		{#key s.v4}
			<meta name="n102" />
		{/key}
		<title>n104 {s.v7}</title>
	{/if}
</svelte:head>
{#if s.v0}
	<C3 {s} />
	<C4 {s} />
{:else}
	{#if s.v1}
		<p title="n92"></p>
		<p title="n93"></p>
	{:else}
		<p title="n94"></p>
	{/if}
	{#each [...s.v3] as k (k)}
		<p title="n95"></p>
		<p title="n96"></p>
	{/each}
{/if}
