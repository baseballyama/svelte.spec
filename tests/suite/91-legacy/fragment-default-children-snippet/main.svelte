<svelte:options runes={false} />
<script>
	import Child from './Child.svelte';
	let n = 1;
</script>

<Child><svelte:fragment><button on:click={() => n++}>{n}</button></svelte:fragment></Child>
