<script>
	let fail = $state(true);
	function make() {
		console.log('make', fail);
		if (fail) {
			const error = new Error('make failed');
			error.fromMake = true;
			throw error;
		}
		return () => console.log('handler');
	}
</script>

<button onclick={make()}>x</button>
<button onclick={() => (fail = false)}>fix</button>
