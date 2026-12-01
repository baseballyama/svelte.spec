<script>
	let count = $state(1);

	function apply($state, value) {
		return $state(value);
	}

	const doubled = apply((v) => v * 2, 21);
</script>

<p>{doubled} {count}</p>
