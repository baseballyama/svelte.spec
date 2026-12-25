<svelte:options runes={false} />

<script>
	let x = $state.foo(0);
</script>

<p>{typeof x}</p>
