<svelte:options runes={true} />

<script>
	import Child from './Child.svelte';
</script>

<Child let:v>{v}</Child>
