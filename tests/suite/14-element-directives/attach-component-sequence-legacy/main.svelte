<svelte:options runes={false} />

<script>
	import Child from './Child.svelte';
	const a = () => {};
	const b = () => {};
</script>

<Child {@attach a, b} />
