<script>
	let state = $state('unset');
	function make() {
		console.log('evaluated');
		return () => {};
	}
</script>

<svelte:document onvisibilitychange={make()} bind:visibilityState={state} />
<p>{state}</p>
