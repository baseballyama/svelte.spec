<script>
	const deferred = Promise.withResolvers();
	export function settle() {
		deferred.resolve();
	}
	function boom() {
		throw new Error('pending');
	}
</script>

<svelte:boundary>
	{#await deferred.promise}
		<p>{boom()}</p>
	{:then}
		<p>resolved</p>
	{/await}
	{#snippet failed(error)}<p>failed: {error.message}</p>{/snippet}
</svelte:boundary>
