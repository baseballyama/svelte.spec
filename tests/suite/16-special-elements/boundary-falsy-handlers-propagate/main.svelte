<script>
	function fail() {
		const error = new Error('x');
		error.code = 'spec_render_error';
		throw error;
	}
</script>

<svelte:boundary failed={false} onerror={0}>
	{fail()}
</svelte:boundary>
