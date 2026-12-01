<script>
	function click() {
		const error = new Error('click');
		error.code = 'spec_user_click_error';
		throw error;
	}
</script>

<svelte:boundary onerror={() => console.log('onerror')}>
	<button onclick={click}>x</button>
	{#snippet failed()}<p>failed</p>{/snippet}
</svelte:boundary>
