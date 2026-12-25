<script>
	import Child from './Child.svelte';
	const get = (value) => Promise.resolve(value);
	const f = () => {};
</script>

<svelte:component this={Child} x={await get(1)} />
