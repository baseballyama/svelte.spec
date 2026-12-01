<script>
	import Child from './Child.svelte';
	const a = () => {};
	const b = () => {};
</script>

<svelte:component this={Child} {@attach a, b} />
