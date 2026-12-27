<svelte:options runes={false} />

<script>
	import Child from './Child.svelte';
</script>

<Child let:data-x={y}>{y}</Child>
