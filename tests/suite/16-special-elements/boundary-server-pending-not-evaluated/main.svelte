<script>
	function evaluate() {
		console.log('content evaluated');
		return 'content';
	}
</script>

{#snippet loading()}<p>loading</p>{/snippet}
<svelte:boundary pending={loading}>
	<p>{evaluate()}</p>
</svelte:boundary>
