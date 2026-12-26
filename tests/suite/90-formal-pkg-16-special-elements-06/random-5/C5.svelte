<script>
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';
	let { s } = $props();
	const D8 = $derived([C6, C7][s.v4]);
</script>

{#if s.v1}
	<meta name="n46" />
{:else}
	<meta name="n47" />
{/if}
<D8 {s} />
<svelte:head>
	<title>n62 {s.v7} {s.v5}</title>
	<C9 {s} />
	<C10 {s} />
</svelte:head>
