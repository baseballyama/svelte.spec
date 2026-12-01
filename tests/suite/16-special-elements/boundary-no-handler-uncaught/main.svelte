<script>
	function fail() {
		const error = new Error('x');
		error.code = 'spec_render_error';
		throw error;
	}
</script>

<svelte:boundary pending={null}>
	{fail()}
</svelte:boundary>
