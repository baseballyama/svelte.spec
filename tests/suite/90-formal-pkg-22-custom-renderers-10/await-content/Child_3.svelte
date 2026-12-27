<svelte:options runes={true} customRenderer="./z.js" />
<script>
	import Deep_3 from './Deep_3.svelte';
	let { v3, v1 } = $props();
</script>
<b>{v3}</b><Deep_3 v1={v1} />
