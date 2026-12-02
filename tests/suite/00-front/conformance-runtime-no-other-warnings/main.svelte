<script>
	const value = $state({ name: 'x', items: [1, 2] });
	const snapshot = $state.snapshot(value);
</script>

<p>{snapshot.name}</p>
