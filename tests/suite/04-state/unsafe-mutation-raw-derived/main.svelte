<script>
	$effect(() => {});

	let count = $state(0);
	let other = $state.raw({});
	let doubled = $derived.by(() => {
		other = { count };
		return count * 2;
	});
</script>

<p>{doubled}</p>
