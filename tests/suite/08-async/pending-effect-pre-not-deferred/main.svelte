<script>
	import Child from './Child.svelte';

	const deferred = Promise.withResolvers();
	let count = $state(0);
</script>

<button onclick={() => count++}>increment</button>
<button onclick={() => deferred.resolve('done')}>resolve</button>

<svelte:boundary>
	<Child {count} promise={deferred.promise} />

	{#snippet pending()}
		<p>loading</p>
	{/snippet}
</svelte:boundary>
