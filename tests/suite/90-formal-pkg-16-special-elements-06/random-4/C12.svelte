<script>
	import C13 from './C13.svelte';
	import C14 from './C14.svelte';
	import C16 from './C16.svelte';
	let { s } = $props();
	const D15 = $derived([C13, C14][s.v4]);
</script>

<D15 {s} />
<svelte:head>
	<C16 {s} />
	<title>n30 {s.v5}</title>
</svelte:head>
