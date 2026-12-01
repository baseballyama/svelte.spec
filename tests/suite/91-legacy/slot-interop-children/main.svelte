<svelte:options runes={false} />
<script>
	import Child from './Child.svelte';
	let n = 0;
</script>

<Child><button on:click={() => n++}>{n}</button></Child>
