<script>
	// an effect gives the component a component context, so that runes mode is known while it initializes
	$effect(() => {});

	let count = $state(0);
	const box = $state({ value: 0 });
	let doubled = $derived.by(() => {
		box.value = count;
		return count * 2;
	});
	const initial = doubled;
</script>

<p>{initial}</p>
