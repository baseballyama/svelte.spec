<script>
	let count = $state(null);
	let seen = $state('');

	$effect(() => {
		$inspect.trace();
		seen = String(count);
	});
</script>

<button onclick={() => count++}>{seen}</button>
