<script>
	const fulfilled = Promise.withResolvers();
	const rejected = Promise.withResolvers();
	const unhandled = Promise.withResolvers();

	export function settle() {
		fulfilled.resolve();
		rejected.reject(new Error('original'));
		unhandled.reject(new Error('rejection'));
	}

	function boom(message) {
		throw new Error(message);
	}
</script>

<svelte:boundary>
	{#await fulfilled.promise}<p>loading then</p>{:then}<p>{boom('then')}</p>{/await}
	{#snippet failed(error)}<p>failed: {error.message}</p>{/snippet}
</svelte:boundary>
<svelte:boundary>
	{#await rejected.promise}<p>loading catch</p>{:catch}<p>{boom('catch')}</p>{/await}
	{#snippet failed(error)}<p>failed: {error.message}</p>{/snippet}
</svelte:boundary>
<svelte:boundary>
	{#await unhandled.promise}<p>loading rejection</p>{/await}
	{#snippet failed(error)}<p>failed: {error.message}</p>{/snippet}
</svelte:boundary>
