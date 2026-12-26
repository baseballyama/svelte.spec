<script>
	import C12 from './C12.svelte';
	import C13 from './C13.svelte';
	let { s } = $props();
	const D14 = $derived([C12, C13][s.v4]);
</script>

<meta name="n38" />
<svelte:head>
	{#if s.v0}
		<meta name="n39" />
		<meta name="n40" />
	{:else}
		<meta name="n41" />
		<title>n48 {s.v7}</title>
	{/if}
	<title>n49 {s.v5}</title>
	<D14 {s} />
</svelte:head>
