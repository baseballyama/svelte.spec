<svelte:options runes={true} customRenderer="./z.js" />
<script>
	import Deep_4 from './Deep_4.svelte';
	let { v3, v1 } = $props();
</script>
<b>{v3}</b><Deep_4 v1={v1} />
