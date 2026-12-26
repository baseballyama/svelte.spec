<script>
	import C20 from './C20.svelte';
	import C21 from './C21.svelte';
	let { s } = $props();
	const D22 = $derived([C20, C21][s.v4]);
</script>

<svelte:head>
	{#each [...s.v2] as k (k)}
		<meta name="n27" />
		<meta name="n28" />
		<title>n29 {s.v6}</title>
	{/each}
</svelte:head>
<D22 {s} />
