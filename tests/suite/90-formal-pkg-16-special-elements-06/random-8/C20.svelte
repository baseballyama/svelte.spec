<script>
	import C21 from './C21.svelte';
	import C22 from './C22.svelte';
	let { s } = $props();
	const D23 = $derived([C21, C22][s.v4]);
</script>

<D23 {s} />
<div title="n32">
	<p title="n33"></p>
</div>
<svelte:head>
	{#if s.v1}
		<meta name="n34" />
		<title>n37 {s.v6}</title>
	{:else}
		<meta name="n35" />
	{/if}
	<meta name="n36" />
</svelte:head>
