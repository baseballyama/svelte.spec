<script>
	import Child from './Child.svelte';
	const a = () => {};
</script>

<svelte:component this={Child} use:a />
