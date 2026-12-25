<script>
	import Child from './Child.svelte';
	const get = (value) => Promise.resolve(value);
	const f = () => {};
</script>

{#if f}{#each [1] as x}<Child><p>{x}{await get(1)}</p></Child>{/each}{/if}
