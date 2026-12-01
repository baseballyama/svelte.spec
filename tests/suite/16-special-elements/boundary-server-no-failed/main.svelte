<script>
	function fail() {
		const error = new Error('x');
		error.code = 'spec_server_error';
		throw error;
	}
</script>

<svelte:boundary onerror={() => console.log('onerror')}>
	{fail()}
</svelte:boundary>
