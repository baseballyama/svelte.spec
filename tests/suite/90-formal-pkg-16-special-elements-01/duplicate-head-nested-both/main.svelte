<script>
	import Child from './Child.svelte';
	const c = true;
	const list = [1];
	const promise = null;
</script>

<div><svelte:head /></div>
{#if c}<svelte:head />{/if}
