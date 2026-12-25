<script>
	import Child from './Child.svelte';
	const c = true;
	const list = [1];
	const promise = null;
</script>

<svelte:document />
{#each list as item}{item}{:else}<svelte:document />{/each}
