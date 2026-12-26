<script>
	import C14 from './C14.svelte';
	import C15 from './C15.svelte';
	import C17 from './C17.svelte';
	import C18 from './C18.svelte';
	import C20 from './C20.svelte';
	import C25 from './C25.svelte';
	import C27 from './C27.svelte';
	let { s } = $props();
	const D16 = $derived([C14, C15][s.v4]);
	const D19 = $derived([C17, C18][s.v4]);
	const D26 = $derived([C20, C25][s.v4]);
</script>

{#each [...s.v2] as k (k)}
	<D16 {s} {k} />
	<D19 {s} {k} />
{/each}
<D26 {s} />
<svelte:head>
	{#if s.v0}
		<C27 {s} />
		<title>n38 {s.v7}</title>
	{/if}
	<title>n39 {s.v7}</title>
</svelte:head>
