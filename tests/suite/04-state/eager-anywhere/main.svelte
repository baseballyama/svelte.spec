<script>
	let count = $state(0);
	const initial = $state.eager(count);
	function read() {
		return $state.eager(count);
	}
</script>

<p title={String($state.eager(count))}>{$state.eager(count)} {initial} {read()}</p>
