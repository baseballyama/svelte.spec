<script>
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	import C12 from './C12.svelte';
	import C17 from './C17.svelte';
	import C19 from './C19.svelte';
	let { s } = $props();
	const D11 = $derived([C6, C7][s.v4]);
	const D18 = $derived([C12, C17][s.v4]);
</script>

<svelte:head>
	<D11 {s} />
</svelte:head>
<D18 {s} />
<C19 {s} />
