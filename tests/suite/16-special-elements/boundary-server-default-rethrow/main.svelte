<script>
	function fail() {
		const error = new Error('x');
		error.code = 'spec_server_error';
		throw error;
	}
</script>

<svelte:boundary>
	{fail()}
	{#snippet failed()}<p>failed</p>{/snippet}
</svelte:boundary>
