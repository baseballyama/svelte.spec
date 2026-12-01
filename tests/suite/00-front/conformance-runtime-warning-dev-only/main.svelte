<script>
	const value = $state({ name: 'x', fn: () => {} });
	const snapshot = $state.snapshot(value);
</script>

<p>{snapshot.name}</p>
