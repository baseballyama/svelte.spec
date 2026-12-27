<svelte:options runes={true} customRenderer="./a.js" />
<script>
	import Deep_1 from './Deep_1.svelte';
	let { v3 } = $props();
</script>
{v3}<Deep_1 v3={v3} />
