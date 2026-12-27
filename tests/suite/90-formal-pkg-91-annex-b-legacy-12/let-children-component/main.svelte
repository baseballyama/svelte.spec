<svelte:options runes={false} />

<script>
	import Child from './Child.svelte';
</script>

<Child let:v>{v}</Child>
