<script>
	import C8 from './C8.svelte';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';
	let { s } = $props();
</script>

<svelte:head>
	<title>n25 {s.v1 ? s.v5 : s.v6}</title>
	{#each [...s.v3] as k (k)}
		{#if s.v0}
			<meta name="n20" />
		{/if}
		{#key s.v4}
			<meta name="n21" />
			<meta name="n22" />
		{/key}
	{/each}
	{#key s.v4}
		{#each [...s.v3] as k (k)}
			<meta name="n23" />
		{/each}
		<C8 {s} />
	{/key}
</svelte:head>
{#key s.v4}
	<C9 {s} />
	<C10 {s} />
{/key}
