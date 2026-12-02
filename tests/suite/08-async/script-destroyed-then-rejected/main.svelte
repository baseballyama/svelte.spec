<script>
	import Child from './Child.svelte';

	let show = $state(true);
	const d = Promise.withResolvers();
</script>

<button onclick={() => (show = false)}>hide</button>
<button onclick={() => d.reject(new Error('late'))}>reject</button>

<svelte:boundary>
	{#if show}
		<Child p={d.promise} />
	{/if}

	{#snippet pending()}
		<i>loading</i>
	{/snippet}

	{#snippet failed()}
		<i>failed</i>
	{/snippet}
</svelte:boundary>
