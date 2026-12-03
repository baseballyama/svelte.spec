<script>
	import Child from './Child.svelte';
	const f = () => {};
</script>

<Child on:row={f}>
	{#snippet row()}x{/snippet}
</Child>
