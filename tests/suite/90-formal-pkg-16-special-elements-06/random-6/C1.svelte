<script>
	import C2 from './C2.svelte';
	let { s } = $props();
</script>

<svelte:head>
	{#if s.v0}
		<meta name="n68" />
		<meta name="n69" />
	{/if}
	{#if s.v1}
		<meta name="n70" />
		<title>n72 {'l'} {s.v5}</title>
	{:else}
		<meta name="n71" />
	{/if}
</svelte:head>
<C2 {s} />
<meta name="n67" />
