<script>
	function fail() {
		throw new Error('x');
	}
</script>

<div>
	<svelte:boundary failed={false} onerror={(e) => console.log('onerror ' + e.message)}>
		<p>content</p>
		{fail()}
	</svelte:boundary>
</div>
