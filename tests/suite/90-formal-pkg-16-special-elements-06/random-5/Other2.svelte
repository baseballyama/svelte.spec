<script>
	import C11 from './C11.svelte';
	import C12 from './C12.svelte';
	import C13 from './C13.svelte';
	import C16 from './C16.svelte';
	let { s } = $props();
	const D15 = $derived([C12, C13][s.v4]);
</script>

{#key s.v4}
	<C11 {s} />
{/key}
<svelte:head>
	<D15 {s} />
	<C16 {s} />
</svelte:head>
