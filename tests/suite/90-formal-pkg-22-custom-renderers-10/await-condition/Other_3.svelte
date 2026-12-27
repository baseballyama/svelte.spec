<svelte:options runes={true} customRenderer="./z.js" />
<script>
	import Deep_3 from './Deep_3.svelte';
	let { v3 } = $props();
</script>
{v3}<Deep_3 v3={v3} />
