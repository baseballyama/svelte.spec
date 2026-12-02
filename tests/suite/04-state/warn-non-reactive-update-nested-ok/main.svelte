<svelte:options runes />

<script>
	function make() {
		let inner = 0;
		inner = 1;
		return inner;
	}
</script>

<p>{make()}</p>
