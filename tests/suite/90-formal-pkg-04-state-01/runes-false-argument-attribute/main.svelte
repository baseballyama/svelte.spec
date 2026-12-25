<svelte:options runes={false} />

<script>
	let x = f($state(0)); function f(y) { return y; }
</script>

<p>{typeof x}</p>
