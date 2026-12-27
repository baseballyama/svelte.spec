<script>
	// svelte-ignore foo, avoid-is, state_referenced_locally
	let a = 1;
	/* svelte-ignore foo bar */
	let b = a;
	// svelte-ignore baz
</script>

<!-- svelte-ignore foo, foo, a11y-hidden, block_empty, bar -->
<p>{a}{b}</p>
<!-- svelte-ignore qux -->
