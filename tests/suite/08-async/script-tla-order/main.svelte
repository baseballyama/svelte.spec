<script>
	import Child from './Child.svelte';

	const deferred = Promise.withResolvers();
</script>

<button onclick={() => deferred.resolve('ready')}>resolve</button>

<svelte:boundary>
	<Child promise={deferred.promise} />

	{#snippet pending()}
		<p>loading</p>
	{/snippet}
</svelte:boundary>
