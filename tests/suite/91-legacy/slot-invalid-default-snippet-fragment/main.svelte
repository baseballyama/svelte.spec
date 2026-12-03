<svelte:options runes={false} />
<script>
	import Child from './Child.svelte';
</script>

<Child><svelte:fragment let:x>{x}</svelte:fragment></Child>
