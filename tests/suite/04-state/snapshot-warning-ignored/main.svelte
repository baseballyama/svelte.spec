<script>
	const data = $state({ fn: () => {}, n: 1 });
	// svelte-ignore state_snapshot_uncloneable
	const copy = $state.snapshot(data);
</script>

<p>{copy.n}</p>
