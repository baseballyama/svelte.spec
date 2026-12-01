<script>
	let width = $state(5);
	function make(name) {
		console.log('evaluated ' + name);
		return () => {};
	}
</script>

<svelte:window onresize={make('resize')} bind:innerWidth={width} />
<p>{width}</p>
