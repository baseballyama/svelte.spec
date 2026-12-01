<script>
	// an effect gives the component a component context, so that runes mode is known while it initializes
	$effect(() => {});

	let count = $state(0);
	let other = $state(0);
	let doubled = $derived.by(() => {
		other = count;
		return count * 2;
	});
	const initial = doubled;
</script>

<p>{initial}</p>
