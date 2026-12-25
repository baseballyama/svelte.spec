<script>
	const pending = {};
	const wait = (key) => new Promise((resolve, reject) => (pending[key] = { resolve, reject }));

	globalThis.__error_pending_boundary = pending;
</script>

{#snippet loading()}<p>loading</p>{/snippet}

<svelte:boundary pending={loading}>
	<p>{await wait('a')}</p>
	<i>{await wait('b')}</i>
	{#snippet failed(error)}<p>failed {error.message}</p>{/snippet}
</svelte:boundary>
<svelte:boundary pending={loading}>
	<p>{await wait('c')}</p>
	<svelte:boundary><i>{await wait('d')}</i></svelte:boundary>
	{#snippet failed(error)}<p>failed {error.message}</p>{/snippet}
</svelte:boundary>
