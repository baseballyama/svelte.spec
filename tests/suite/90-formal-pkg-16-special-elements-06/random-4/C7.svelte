<script>
	import C8 from './C8.svelte';
	import C9 from './C9.svelte';
	let { s } = $props();
	const D10 = $derived([C8, C9][s.v4]);
</script>

<svelte:head>
	<title>n49 {s.v5}</title>
	<D10 {s} />
</svelte:head>
{#each [...s.v3] as k (k)}
	<meta name="n43" />
{/each}
{#each [...s.v2] as k (k)}
	<meta name="n44" />
	<meta name="n45" />
{/each}
