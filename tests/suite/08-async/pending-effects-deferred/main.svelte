<script>
	import Child from './Child.svelte';

	const deferred = Promise.withResolvers();

	$effect(() => {
		console.log('outside');
	});
</script>

<button onclick={() => deferred.resolve('done')}>resolve</button>

<svelte:boundary>
	<Child promise={deferred.promise} />

	{#snippet pending()}
		<p>loading</p>
	{/snippet}
</svelte:boundary>
