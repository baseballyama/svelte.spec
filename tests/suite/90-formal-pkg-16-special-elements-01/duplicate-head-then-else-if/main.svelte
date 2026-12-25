<script>
	import Child from './Child.svelte';
	const c = true;
	const list = [1];
	const promise = null;
</script>

<svelte:head />
{#if c}a{:else if !c}<svelte:head />{/if}
