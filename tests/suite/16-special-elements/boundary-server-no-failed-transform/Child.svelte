<script>
	function fail() {
		throw new Error('component error');
	}
</script>

<svelte:boundary onerror={() => console.log('onerror')}>
	<p>{fail()}</p>
</svelte:boundary>
