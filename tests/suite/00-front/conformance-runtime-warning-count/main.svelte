<script>
	const a = $state({ name: 'a', fn: () => {} });
	const b = $state({ name: 'b', fn: () => {} });
	const snapshots = [$state.snapshot(a), $state.snapshot(b)];
</script>

<p>{snapshots.map((s) => s.name).join(',')}</p>
