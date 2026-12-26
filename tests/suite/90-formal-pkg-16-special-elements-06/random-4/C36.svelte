<script>
	import C37 from './C37.svelte';
	import C38 from './C38.svelte';
	import C40 from './C40.svelte';
	let { s } = $props();
	const D39 = $derived([C37, C38][s.v4]);
</script>

<svelte:head>
	<D39 {s} />
	<title>n69 {s.v5}</title>
</svelte:head>
{#if s.v1}
	<p title="n58"></p>
{/if}
<C40 {s} />
