<script>
	let done = $state(false);
	$effect(() => {
		const id = setTimeout(() => {
			done = true;
			const error = new Error('late');
			error.code = 'spec_user_timeout_error';
			throw error;
		});
		return () => clearTimeout(id);
	});
</script>

<svelte:boundary onerror={() => console.log('onerror')}>
	<p>{done}</p>
	{#snippet failed()}<p>failed</p>{/snippet}
</svelte:boundary>
