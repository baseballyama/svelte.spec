<script>
	import C23 from './C23.svelte';
	import C24 from './C24.svelte';
	import C26 from './C26.svelte';
	let { s } = $props();
	const D25 = $derived([C23, C24][s.v4]);
</script>

<meta name="n72" />
<svelte:head>
	{#each [...s.v2] as k (k)}
		<meta name="n78" />
		<title>n86 {s.v7}</title>
	{/each}
	<D25 {s} />
	<title>n87 {s.v7} {'l'}</title>
</svelte:head>
<C26 {s} />
