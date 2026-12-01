<script>
	let count = $state(3);
	const initial = $state.eager(count * 2);
</script>

<p title={String($state.eager(count))}>{$state.eager(count)} {initial}</p>
