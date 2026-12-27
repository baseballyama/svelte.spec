<svelte:options runes={true} customRenderer="./a.js" />
<script>
	import Deep_1 from './Deep_1.svelte';
	let { v3, v1 } = $props();
</script>
<b>{v3}</b><Deep_1 v1={v1} />
