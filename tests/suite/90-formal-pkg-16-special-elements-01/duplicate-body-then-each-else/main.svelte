<script>
	import Child from './Child.svelte';
	const c = true;
	const list = [1];
	const promise = null;
</script>

<svelte:body />
{#each list as item}{item}{:else}<svelte:body />{/each}
