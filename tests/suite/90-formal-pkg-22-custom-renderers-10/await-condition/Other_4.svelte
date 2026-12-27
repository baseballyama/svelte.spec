<svelte:options runes={true} customRenderer="./z.js" />
<script>
	import Deep_4 from './Deep_4.svelte';
	let { v3 } = $props();
</script>
{v3}<Deep_4 v3={v3} />
