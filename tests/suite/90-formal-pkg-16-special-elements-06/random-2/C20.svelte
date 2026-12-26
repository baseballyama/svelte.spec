<script>
	import C21 from './C21.svelte';
	import C22 from './C22.svelte';
	import C23 from './C23.svelte';
	let { s } = $props();
	const D24 = $derived([C22, C23][s.v4]);
</script>

<svelte:head>
	<C21 {s} />
	<D24 {s} />
</svelte:head>
{#if s.v1}
	<p title="n13"></p>
	<p title="n14"></p>
{:else}
	<p title="n15"></p>
	<p title="n16"></p>
{/if}
