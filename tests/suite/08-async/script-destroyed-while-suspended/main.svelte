<script>
	import Child from './Child.svelte';

	let show = $state(true);
	const d = Promise.withResolvers();
</script>

<button onclick={() => (show = false)}>hide</button>
<button onclick={() => d.resolve('X')}>resolve</button>

<svelte:boundary>
	{#if show}
		<Child p={d.promise} />
	{/if}

	{#snippet pending()}
		<i>loading</i>
	{/snippet}
</svelte:boundary>
